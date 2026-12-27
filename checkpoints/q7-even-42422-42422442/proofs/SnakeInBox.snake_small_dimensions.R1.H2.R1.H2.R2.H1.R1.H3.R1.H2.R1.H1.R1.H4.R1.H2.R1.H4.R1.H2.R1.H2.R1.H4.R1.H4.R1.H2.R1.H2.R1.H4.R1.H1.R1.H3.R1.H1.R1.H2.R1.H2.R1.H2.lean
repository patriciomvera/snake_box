import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 11812323342) (lf 57349)) (node (lf 11068532857727317475340) (lf 1144019869408149568) (lf 118760409858116) (lf 11068532857727317475340)) (node (lf 44535120453641) (lf 9372026949020989390894) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 138000521805862) (lf 7449927751) (lf 7449927751))) (node (node (lf 4899086345) (lf 3522875) (lf 114359142055956) (lf 4899086345)) (node (lf 16308936883) (lf 1144052854756982908) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 7527172402059630149686) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1130534364192292972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 172037) (lf 3178869) (lf 91270471270436) (lf 172037)) (node (lf 9076653869361651826838) (lf 16643981328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 123158724870216) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 7674674271766769500168) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15369347237) (lf 1116987276527599660) (lf 891820490170613828) (lf 15369347237)) (node (lf 8523341879) (lf 8265105209906579554348) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 9298276037806919712880) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968232630) (lf 7969732107153134878732) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1597587) (lf 3211535) (lf 6789077440436839301140) (lf 1597587)) (node (lf 130303739076749) (lf 1008918479804039244) (lf 8707908146763358076998) (lf 130303739076749)) (node (lf 114912455614661) (lf 8265006135112823734324) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 138004279984232) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582149) (lf 3227975) (lf 7305649325995941199894) (lf 24740152582149)) (node (lf 93091568025198314593222676) (lf 900815587817930768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730823) (lf 131953610063926) (lf 16040730823) (lf 16040730823)) (node (lf 8855504637150434525356) (lf 7231754255613330292744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159239) (lf 3539325) (lf 9076626836764408348708) (lf 12282159239)) (node (lf 136902151184567) (lf 8264925065921484406828) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 131955086458956) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 108860778528776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282355879) (lf 1144009973803499566) (lf 14496956504) (lf 12282355879)) (node (lf 175926223028284) (lf 7379508373079091216430) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709823844560) (lf 1130537656016338952) (lf 123709823844560) (lf 123709823844560)) (node (lf 136905775554793) (lf 7305739392490930634764) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 6789149498030877360148) (lf 13221568645)) (node (lf 97318524510375) (lf 16643981347) (lf 8707908156658962727000) (lf 97318524510375)) (node (lf 128107668971721) (lf 9150503893848021368884) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 16845832248) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448974183116652550) (lf 3490135) (lf 7231952421693516349462) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 864791188308672528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 9372080996614564446262) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 7231790284410349322248) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261056277933637652) (lf 112163272884240) (lf 9076861023945032040484) (lf 1261056277933637652)) (node (lf 1548459) (lf 7084369473998944649260) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 9298276018015710412876) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135043461982748852) (lf 5460875833932270125068) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15637880999) (lf 1144013272338382900) (lf 8707755016679445807160) (lf 15637880999)) (node (lf 1728707) (lf 7527136368864564609070) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130485979774369812) (lf 1925283) (lf 1925283)) (node (lf 1024123) (lf 8707800028486463782924) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 7969822183543728963604) (lf 2617434119)) (node (lf 132503030849709) (lf 1144031966183538774) (lf 132503030849709) (lf 132503030849709)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1130538759688732742) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 3309923) (lf 8560226081394077073430) (lf 10035389073414974177288)) (node (lf 93696104703966975552176150) (lf 13422362640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948553) (lf 136352327729216) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 8559964864919107715080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 319523) (lf 783720904101576748) (lf 7969885243834116915238) (lf 319523)) (node (lf 8389107765) (lf 9150485875051465343020) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 139654620758136) (lf 1810643) (lf 1810643)) (node (lf 136905775538359) (lf 8559955859918876213260) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936280432230536) (lf 1116999922186387510) (lf 130854232637496) (lf 1044936280432230536)) (node (lf 12027736542807803314182) (lf 117659421818926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 138000521674774) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054572732) (lf 8559955861018387841038) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 7969876223440722624526) (lf 1138821)) (node (lf 97318390292621) (lf 13422362691) (lf 129755526299716) (lf 97318390292621)) (node (lf 48933703852101) (lf 7084369478396991160372) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 1130517866820010022) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 3440961) (lf 8707908119275567382548) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 819749693805658128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 8855337975369133785142) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1130538762373087342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12080816274) (lf 3342711) (lf 972874287541846052) (lf 12080816274)) (node (lf 3825655861) (lf 1144037459110920208) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 139651399532616) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 101164197019656) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517413499013) (lf 1144008874291871788) (lf 13154779204) (lf 99517413499013)) (node (lf 1581247) (lf 9371909854331165917228) (lf 1581247) (lf 1581247)) (node (lf 8523604055) (lf 1130484879457419272) (lf 8523604055) (lf 8523604055)) (node (lf 2039929) (lf 90169349013516) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 9076473705580984451092) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 1117004868713644108) (lf 135253218738246) (lf 8707655931444491223180)) (node (lf 119311039013063) (lf 9371810779537410097204) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807751488355205487820872) (lf 138005219508342) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3020005381) (lf 3424585) (lf 9002749780780306956310) (lf 3020005381)) (node (lf 99517816152213) (lf 1116988373152940048) (lf 99517816152213) (lf 99517816152213)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 9076428662987640897544) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 3441023) (lf 8560172045895129923620) (lf 963870385950048390)) (node (lf 16711622837) (lf 9371729710346070769708) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270018969750) (lf 8265105227498765598796) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104933028083) (lf 9076734907762302648328) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15503646887) (lf 12080021539) (lf 16376004724) (lf 15503646887)) (node (lf 12953575601) (lf 8264952088618760306734) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 828739305504964620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456441) (lf 101164465455116) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 828759098391986196) (lf 11074183301)) (node (lf 96218744414351) (lf 16912449571) (lf 134154915053656) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 123157382692916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 1130531062973005892) (lf 15638241481) (lf 15638241481))) (node (node (lf 1215997189231337478) (lf 3539291) (lf 8560117995003019984918) (lf 1215997189231337478)) (node (lf 9002857885867424645268) (lf 1008906378532012048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 9150485886046581620800) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485231) (lf 8559955857719852957704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 156136825323532) (lf 117658683621392) (lf 828759099599945766) (lf 156136825323532)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 123159866687688) (lf 131955757547606) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440377399) (lf 7231763265011608305676) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15637815461) (lf 918834390481076278) (lf 7969930289725995352120) (lf 15637815461)) (node (lf 11953940559313576148996) (lf 7896107279136445759534) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 138000521658388) (lf 1876069) (lf 1876069)) (node (lf 2089211) (lf 8707836057283482812428) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 7305793440084505690132) (lf 10134560903)) (node (lf 12953460909) (lf 1080987068958376032) (lf 12953460909) (lf 12953460909)) (node (lf 59928820162629) (lf 9372026952319524274228) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 1130534362313244752) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1204243) (lf 3228009) (lf 8707908120375079010326) (lf 1204243)) (node (lf 135802505339063) (lf 1117002666804314128) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 9371909865326282195008) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 90169080578056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368227) (lf 864785697394393132) (lf 8560262118987189125158) (lf 1368227)) (node (lf 12953559221) (lf 7896125292435443646508) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 9150666042126304673878) (lf 2056403) (lf 2056403)) (node (lf 136905775440087) (lf 792716007184711692) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3154468875) (lf 1144021519950659638) (lf 7969885260326791331908) (lf 3154468875)) (node (lf 15503794375) (lf 138550143057966) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1130517865746268182) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902529118) (lf 792723703900438542) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9076734911060837531662) (lf 1138823)) (node (lf 130303739125901) (lf 1117002669690388552) (lf 7969930297422576746566) (lf 130303739125901)) (node (lf 48933166948361) (lf 8855256909476329340980) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3547567) (lf 129752305074196) (lf 11476787339)) (node (lf 29140480991253) (lf 11543085072) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 112162400469046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 16846340214) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691175955) (lf 3187075) (lf 11812503588) (lf 3691175955)) (node (lf 8120639543) (lf 1135043453861691408) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 9298167929425630068808) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 8560172030501967134728) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412526040113556504708) (lf 864786796906020910) (lf 13288996934) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 9371954890327439704108) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 1130504670667014152) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440295513) (lf 882802293383659532) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 6789140490831622602772) (lf 2483134469)) (node (lf 1433647) (lf 1144026468625399884) (lf 118761215164496) (lf 1433647)) (node (lf 119310502125705) (lf 8855337974269622157364) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044872) (lf 1130517868027969592) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 94567463469188) (lf 3457357) (lf 7305658333195195957270) (lf 94567463469188)) (node (lf 103916265447573) (lf 864790088797028368) (lf 103916265447573) (lf 103916265447573)) (node (lf 114362766901390) (lf 9150593966940080570422) (lf 114362766901390) (lf 114362766901390)) (node (lf 69826572574767) (lf 7674485120582419595272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825393673) (lf 136350381572163) (lf 108862657576996) (lf 3825393673)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 66526963769431) (lf 9371909871923351961676) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028021) (lf 8707908112678497615880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879637157) (lf 963869287243235380) (lf 7969876246530466807864) (lf 11879637157)) (node (lf 869299194305118384) (lf 7527091332868290822190) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 1130533258238197772) (lf 1876163) (lf 1876163)) (node (lf 136905641107641) (lf 8560172032700990390284) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1105927) (lf 3326245) (lf 972874286468104212) (lf 1105927)) (node (lf 7010555477762724118670) (lf 17046986878) (lf 134155988795496) (lf 7010555477762724118670)) (node (lf 8560262142083443753096) (lf 139650057355316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016073) (lf 1130538759554515012) (lf 16712016073) (lf 16712016073))) (node (node (lf 11745222791) (lf 3440993) (lf 7674728322658879438870) (lf 11745222791)) (node (lf 65424767508519) (lf 1144014369366392848) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632368042000) (lf 7896125303430559924288) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 6051207670890045292552) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237135) (lf 131948912074768) (lf 7231952430489609371686) (lf 1237135)) (node (lf 1126004373065187498) (lf 105564659515436) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136354476007624) (lf 131956428636256) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975260759) (lf 6051198665889813790732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12416589961) (lf 963870386754863158) (lf 9076734934150581715000) (lf 12416589961)) (node (lf 125907571875973) (lf 9371846805035894243374) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1130512368053829652) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347548) (lf 127552744914956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 107762072190996) (lf 11208351879)) (node (lf 1080969475564880044) (lf 1117024659922944112) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1130533263338471512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3244399) (lf 134150485868566) (lf 12013707411)) (node (lf 135801968418983) (lf 1008918473160097808) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839151123) (lf 9372062987713613070400) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074417) (lf 882802293115224072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29140078338053) (lf 918841537910636588) (lf 134151559610406) (lf 29140078338053)) (node (lf 16980091061) (lf 9298077842039919706156) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 9372062999808240975958) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 7969669056758351577100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15772000427) (lf 12886237248) (lf 7969930296323065118788) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 9150548926545760272430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845)) (node (lf 115457101795695841518534718) (lf 7969732108252646506510) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 127552879132686) (lf 1204363)) (node (lf 103915728511117) (lf 13690830915) (lf 8560262136579375169606) (lf 103915728511117)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 138001864065092) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3293509) (lf 6125057705276382412822) (lf 1155085)) (node (lf 64325255864341) (lf 1144008871808172048) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 9150503894947532996662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 6051162634893771505672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 8560118002699601379364) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 7379481350381815316524) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 9372062992111659581512) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10847144912193109418018) (lf 11677491246) (lf 1098992670099800144) (lf 10847144912193109418018)) (node (lf 1581121) (lf 9298276000423524368428) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1130522262853320712) (lf 123709890961617) (lf 123709890961617)) (node (lf 66528306077753) (lf 1071953477733564428) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 8560027921910960783380) (lf 4630814725)) (node (lf 61026049777679) (lf 15033983072) (lf 129756331606096) (lf 61026049777679)) (node (lf 114912455598217) (lf 112162266251316) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1130534360702631992) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112161729912964) (lf 3244369) (lf 891809493309505558) (lf 112161729912964)) (node (lf 103915996881045) (lf 1080962874132037648) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 9298239977124063477814) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 78074452492296) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5972860937) (lf 100060054863888) (lf 8781623046772594769956) (lf 5972860937)) (node (lf 417835) (lf 8855247897879028072492) (lf 417835) (lf 417835)) (node (lf 66526963769417) (lf 9371954907919625748556) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040563618513076) (lf 129751499767816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416589991) (lf 1008913530995081268) (lf 107764488110136) (lf 12416589991)) (node (lf 680003) (lf 9150404811357684154414) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 138000521609230) (lf 1892547) (lf 1892547)) (node (lf 1121531563521802424) (lf 9076689873965052117004) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 11812372500) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 1117010366271782998) (lf 135255768875116) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 9298122882434240004148) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130531063107223622) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3539297) (lf 7969885235038023893014) (lf 44531361898509)) (node (lf 65424633159703) (lf 1008911876090232848) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9371864829330008408128) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 7231799291609604079624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1843393) (lf 138549404860432) (lf 8781478932684030279718) (lf 1843393)) (node (lf 532541) (lf 9371810775139363586092) (lf 532541) (lf 532541)) (node (lf 1007709) (lf 136355548954736) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 7231790286609372577804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828759099600830600) (lf 1080963973643788342) (lf 8707908139066776682552) (lf 828759099600830600)) (node (lf 1026930679425286276) (lf 8855355985369596788782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 1130537656821645332) (lf 7852564549) (lf 7852564549)) (node (lf 139104664527069) (lf 135249326424076) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 108861583835156) (lf 13356032135)) (node (lf 7717969971) (lf 1144046259834699888) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947084) (lf 8855301946572114755638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630988) (lf 16846094424) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161436819) (lf 3408241) (lf 7231871364596804927524) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 1144026463994478608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 8855355999663247949896) (lf 16309182611) (lf 16309182611)) (node (lf 132507057660081) (lf 1044931879700856840) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10773348927598900822020) (lf 963864889196724268) (lf 936849889374634040) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 9372026976508780085344) (lf 761933) (lf 761933)) (node (lf 140204310192311) (lf 792723703766220812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 24741897609229) (lf 1008911880586788928) (lf 9076734940747651481668) (lf 24741897609229)) (node (lf 57729259987013) (lf 9150593962542034059310) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1130504672546062372) (lf 7986815079) (lf 7986815079)) (node (lf 140204511772862) (lf 9076536752677232869390) (lf 140204511772862) (lf 140204511772862)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 7674674275065304383502) (lf 90119)) (node (lf 11068532865973856059404) (lf 918844280247222339) (lf 8707908145663846449220) (lf 11068532865973856059404)) (node (lf 57730333745223) (lf 9298276001523035996206) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 8560262109091584475156) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 1144052856904466556) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 109963377180726) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 434197) (lf 3277173) (lf 828759099465728036) (lf 434197)) (node (lf 9076653868811560468630) (lf 16912449552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 131954818023496) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919390896) (lf 7969822176946659196936) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12148056197) (lf 1116999921515298860) (lf 936856486444400708) (lf 12148056197)) (node (lf 8523341871) (lf 8855401020266358947884) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 9372063014101892137072) (lf 138553499295948) (lf 138553499295948)) (node (lf 9150697582724241866934) (lf 8560027917512914272268) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 1080976071694614604) (lf 127556637229126) (lf 130304812884109)) (node (lf 119310502125765) (lf 8855301945472603127860) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642343) (lf 138004548419692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3020038157) (lf 3260743) (lf 7969732112650693017622) (lf 3020038157)) (node (lf 101716973740197) (lf 918829986595848208) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027382927) (lf 136351656640566) (lf 14027382927) (lf 14027382927)) (node (lf 9298240007368015970476) (lf 7305541231908302716936) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429642887) (lf 3359103) (lf 101166076067876) (lf 14429642887)) (node (lf 16711622839) (lf 8855220876281263800364) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068102) (lf 136353133035596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528306044981) (lf 7969930263337716285448) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11745419399) (lf 864790095440904244) (lf 15570698344) (lf 11745419399)) (node (lf 175926223028280) (lf 7527082325669036064814) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 1130538755527983112) (lf 843877) (lf 843877)) (node (lf 136905775554777) (lf 7674674273965792755724) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 7674593213570546450452) (lf 10000375941)) (node (lf 97318524510351) (lf 16644333688) (lf 127557845188696) (lf 97318524510351)) (node (lf 119311039013001) (lf 9298077846437966217268) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145189) (lf 1130512371275055172) (lf 16175145189) (lf 16175145189))) (node (node (lf 1215980696489771014) (lf 3359067) (lf 7305739397988488773654) (lf 1215980696489771014)) (node (lf 9002857885867424759956) (lf 900819985864507408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395921) (lf 7527172407557188288576) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735727) (lf 7305577260705321746440) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056277933637640) (lf 1335312) (lf 129753378816036) (lf 1261056277933637640)) (node (lf 2056381) (lf 7527091331768779194412) (lf 2056381) (lf 2056381)) (node (lf 136904298930391) (lf 9372062994310682837068) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 6051171644292049518604) (lf 2023543) (lf 2023543))) (node (node (lf 15637733513) (lf 1144021519816441908) (lf 8781541992974418231352) (lf 15637733513)) (node (lf 1613893) (lf 105564793733166) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130493676355878932) (lf 1990851) (lf 1990851)) (node (lf 1040507) (lf 9076734909961325903884) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 8560117993903508357140) (lf 4764917767)) (node (lf 12953460911) (lf 1080987063388209187) (lf 12953460911) (lf 12953460911)) (node (lf 44535388921925) (lf 9371954894725486215220) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 16845946950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851340) (lf 3342691) (lf 8707800033984021921814) (lf 1225023080250851340)) (node (lf 93696104730989123407757334) (lf 963880277192015888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16175079633) (lf 138551351017536) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 82472499068936) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 352291) (lf 878297596391964716) (lf 8781541983078813581350) (lf 352291)) (node (lf 499757) (lf 9298059827641410191404) (lf 499757) (lf 499757)) (node (lf 1810635) (lf 139654889193596) (lf 1810635) (lf 1810635)) (node (lf 140204444672231) (lf 8707529812508821061644) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936280432214152) (lf 1135007172595253302) (lf 134152767569976) (lf 1044936280432214152)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1130504671606538262) (lf 15638241477) (lf 15638241477)) (node (lf 1139548160517701820) (lf 6051207674188580175886) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 108861181181966) (lf 1204357)) (node (lf 130304007577771) (lf 13423370312) (lf 130855037943876) (lf 130304007577771)) (node (lf 57729796874309) (lf 7527091336166825705524) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1130522264866586662) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3473729) (lf 8781695095570539806740) (lf 1006739467)) (node (lf 1482805) (lf 864785690750451728) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 9150485880549023481910) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 16846274670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 98966046916740) (lf 3424633) (lf 1044931881579905060) (lf 98966046916740)) (node (lf 66524279136309) (lf 1117024657037197328) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 8265105225299742343240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896947) (lf 7305793433487435923464) (lf 7986896947) (lf 7986896947))) (node (node (lf 125906229502117) (lf 1144021519279570988) (lf 936857585956028486) (lf 125906229502117)) (node (lf 17114341567) (lf 8855446056262632734764) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 6789149493632830849036) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 82473304375316) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 1117004870861127756) (lf 8560262142076933308496) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 7527172400960118521908) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044900) (lf 2056368) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5167751181) (lf 3457353) (lf 9076536757075279380502) (lf 5167751181)) (node (lf 134702322573477) (lf 1135002771930857488) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040681615) (lf 9298122883533751631926) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574827) (lf 76974940848136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675913) (lf 3473791) (lf 107763145932836) (lf 1543675913)) (node (lf 16711688377) (lf 6715425585324827770924) (lf 16711688377) (lf 16711688377)) (node (lf 1108003719927611542) (lf 8855401037858544992332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641320629) (lf 114358336749576) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100617059360903) (lf 12080930868) (lf 16510222454) (lf 100617059360903)) (node (lf 12953559225) (lf 9371756733043346669614) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1130504670935449612) (lf 1892581) (lf 1892581)) (node (lf 136905775325369) (lf 7305793435686459179020) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 882802293920530452) (lf 13221666949)) (node (lf 131403384971431) (lf 16912769148) (lf 135254426697816) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 131953475846196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 1130533261996294212) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222795) (lf 3318163) (lf 8707691947592964833302) (lf 11745222795)) (node (lf 1499191) (lf 1080963973643681808) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 9298059838636526469184) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 8707529810309797806088) (lf 16040943791) (lf 16040943791))) (node (node (lf 156136825651220) (lf 117660831105040) (lf 882802295128490022) (lf 156136825651220)) (node (lf 1466539) (lf 9150404810258172526636) (lf 1466539) (lf 1466539)) (node (lf 136354476007638) (lf 136353804124246) (lf 136354476007638) (lf 136354476007638)) (node (lf 69827109511255) (lf 9076437672385918910476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416491657) (lf 12215148598) (lf 8560226100085774745656) (lf 12416491657)) (node (lf 11953940561512599404548) (lf 8855337970971087274030) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 828743703551475732) (lf 7315726437) (lf 7315726437)) (node (lf 2056435) (lf 9076770938758344933388) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 7674728321559367811092) (lf 11208302727)) (node (lf 16174686381) (lf 1117015863829921888) (lf 16174686381) (lf 16174686381)) (node (lf 44535388872717) (lf 9298276004821570879540) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1130537660848177232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 3309929) (lf 127553416003606) (lf 1543675923)) (node (lf 101717107859607) (lf 1135017065582231568) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353737) (lf 9150593972437638709312) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 7305658325498614562824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1400995) (lf 900827139401121836) (lf 8781623047872106397734) (lf 1400995)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 9298239994716249522262) (lf 2056395) (lf 2056395)) (node (lf 136905775440055) (lf 6789077436038792790028) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7181033515) (lf 900825489529700416) (lf 8560181070686570725444) (lf 7181033515)) (node (lf 13490512007) (lf 139649654702126) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 1130522263792844822) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902529086) (lf 6789140487533087719438) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 114358739402766) (lf 1204359)) (node (lf 103915728511141) (lf 1135017070347386952) (lf 8560226107782356140102) (lf 103915728511141)) (node (lf 57729259970569) (lf 9150404814656219037748) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3178821) (lf 130851816718356) (lf 13624270987)) (node (lf 64324987412517) (lf 1080958476085461008) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 7896125297933001785398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 5239505895649074839560) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838659603) (lf 3219847) (lf 7231952429390097743908) (lf 5838659603)) (node (lf 4362543157) (lf 1144050653250650128) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415315) (lf 9371954905720602493000) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368103) (lf 878307492130979886) (lf 972891880533196880) (lf 1368103)) (node (lf 1564847) (lf 9150666019036560490540) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348688) (lf 1130511267736879112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295481) (lf 936845488912203788) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 7231862348601457147924) (lf 4630618117)) (node (lf 25841409253391) (lf 14362001475) (lf 8707908152260916215888) (lf 25841409253391)) (node (lf 128106595147913) (lf 9150485879449511854132) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196226605860028488) (lf 1130522266074546232) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112159649513604) (lf 3490125) (lf 8781397859094644441110) (lf 112159649513604)) (node (lf 134702859493557) (lf 900818886352863248) (lf 134702859493557) (lf 134702859493557)) (node (lf 130855844003982) (lf 9298167919530025418806) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438324271) (lf 7969633025762309292040) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972877321) (lf 107213926793232) (lf 114360215797796) (lf 5972877321)) (node (lf 499755) (lf 98967589650476) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 8855446073854818779212) (lf 6510288983) (lf 6510288983)) (node (lf 136905641205941) (lf 9003056017858387312648) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416508069) (lf 1008905279020367907) (lf 8560172056890246201400) (lf 12416508069)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130537656284774412) (lf 1876131) (lf 1876131)) (node (lf 136904835801273) (lf 107761535320076) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1044931880506163220) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 17046683715) (lf 135255500439656) (lf 8781505959783715651750)) (node (lf 1663051) (lf 8265105214304626065460) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 16845930564) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171591) (lf 3473761) (lf 8560172038198548529174) (lf 1171591)) (node (lf 65424767508503) (lf 900825483422728208) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716465226405969936) (lf 8855355995265201438784) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718383) (lf 6124994647185017716744) (lf 17114718383) (lf 17114718383))) (node (node (lf 1564823) (lf 131954482479120) (lf 7305739406784581795878) (lf 1564823)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 136354475212896) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 6124985642184786214924) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15637881009) (lf 963877534855512118) (lf 114361557975096) (lf 15637881009)) (node (lf 1026932878649893058) (lf 112161863598126) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 1130522263658627092) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 129751768203276) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 7674737328758622568468) (lf 13355835527)) (node (lf 1466419) (lf 1117024662070427760) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 3285391) (lf 135249997512726) (lf 14161191059)) (node (lf 135801968418967) (lf 1080976068271767568) (lf 135801968418967) (lf 135801968418967)) (node (lf 12470512451469747699730) (lf 9372081002112122585152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 132507191877809) (lf 891809492369981448) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773132750418740527108) (lf 11544059948) (lf 135251071254566) (lf 10773132750418740527108)) (node (lf 16980091053) (lf 9371864818334892130348) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 9372081014206750490710) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 9076473701182937939980) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745452171) (lf 12885450816) (lf 8560226106682844512324) (lf 11745452171)) (node (lf 1646665) (lf 9298122879135705120814) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 1130537656955863062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204310388927) (lf 8560027918612425900046) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 129751902421006) (lf 1335435)) (node (lf 130304812916909) (lf 13691805772) (lf 8707836089169320017990) (lf 130304812916909)) (node (lf 57730333745161) (lf 7527136372163099492404) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 138001998282822) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957195) (lf 3342661) (lf 792723704437309462) (lf 1140957195)) (node (lf 64324987297813) (lf 810743593928343568) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415751) (lf 9298077847537477845046) (lf 14027415751) (lf 14027415751)) (node (lf 139104127393965) (lf 6124949611188743929864) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159251) (lf 3441021) (lf 8707691955289546227748) (lf 12282159251)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 9372081006510169096264) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157))) (node (node (lf 10847144907794593103878) (lf 13087653934) (lf 13960085584) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 9372062976718496792620) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305049) (lf 1130531058946473992) (lf 15101305049) (lf 15101305049)) (node (lf 66527500640313) (lf 1098975075497836556) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 8781388850795878055956) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 16107462768) (lf 130855843250256) (lf 11142112669538808283150)) (node (lf 128107668906181) (lf 7896125296833490157620) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016103) (lf 1130537659237564472) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3293521) (lf 972874286602321942) (lf 1171471)) (node (lf 134702859460757) (lf 1116991671687872528) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 9372026953419035902006) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 5534689829625983565832) (lf 16175194347) (lf 16175194347))) (node (node (lf 5973155861) (lf 105564055535632) (lf 118758262374436) (lf 5973155861)) (node (lf 11585104751533025017898) (lf 9150395803058917769260) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510288969) (lf 9150666036628746534988) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863540) (lf 130851011411976) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 11879637129) (lf 1080962877555081268) (lf 7674737348549831868472) (lf 11879637129)) (node (lf 1614019) (lf 9297978763947629002798) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1130517865209397262) (lf 1892515) (lf 1892515)) (node (lf 9187586568371679461560) (lf 108861046964236) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 7231952420594004721684) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 1117010368419266646) (lf 135255903092846) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 9371909858729212428340) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 3195235) (lf 8781541974282720559126) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 1116998268757737488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 117660629778496) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 7305586267904576503816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1835200) (lf 138551552344080) (lf 101166210285606) (lf 1835200)) (node (lf 8389140541) (lf 7527172396562072010796) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 138554572243056) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 7305577262904345001996) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1044936280432230564) (lf 1080971125167358006) (lf 8781695115361749106744) (lf 1044936280432230564)) (node (lf 1026932878448541828) (lf 9150503890549486485550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 1130538756333289492) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527037) (lf 6051198666989325418510) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3391803) (lf 8560226080294565445652) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 1135043456478969976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114897932) (lf 9150449851752004452406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 1130533264412213352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 945853788350218387) (lf 3457393) (lf 7305658340891777351716) (lf 945853788350218387)) (node (lf 9076653869361651925158) (lf 14362001424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089988771729391762) (lf 9150503904843137646664) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132506789224625) (lf 11812274184) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88255274414894044026257412) (lf 1008900885470511148) (lf 972878686393663544) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 136350985551916) (lf 4362592303) (lf 4362592303)) (node (lf 1024093) (lf 9298276029010826690656) (lf 1024093) (lf 1024093)) (node (lf 135805189939383) (lf 6789140486433576091660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 59926403915789) (lf 1080969474624847936) (lf 114362363281476) (lf 59926403915789)) (node (lf 40136939708425) (lf 9298167915131978907694) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130512369127571492) (lf 7047274567) (lf 7047274567)) (node (lf 140204511707326) (lf 90169483231246) (lf 140204511707326) (lf 140204511707326)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8560117990604973473806) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 918844288233209928) (lf 9076843027138708570180) (lf 11068532865973856010252)) (node (lf 48933166964745) (lf 9372062977818008420398) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004103) (lf 3375425) (lf 8707836061681529323540) (lf 13490004103)) (node (lf 16308953267) (lf 783720896249823248) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 7896107283534492270646) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 16846258284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966046916740) (lf 3309941) (lf 882802294994272292) (lf 98966046916740)) (node (lf 1515577) (lf 17046683664) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 136352864600136) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367650955440) (lf 8560117987306438590472) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15369412773) (lf 1135001675037114412) (lf 972885283463430212) (lf 15369412773)) (node (lf 12953575607) (lf 9150548925446248644652) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 9372081028500401651824) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957162926262) (lf 8781388846397831544844) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1089541) (lf 3326223) (lf 7969669061156398088212) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1080976068271767619) (lf 129755660517446) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 9150449850652492824628) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 138004682637422) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167521805) (lf 3293511) (lf 8560027923010472411158) (lf 5167521805)) (node (lf 101716973740181) (lf 11677319184) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730767) (lf 138550679928886) (lf 16040730767) (lf 16040730767)) (node (lf 9298226494919463764140) (lf 7674476113383164837896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429905047) (lf 3383707) (lf 7305793448880598712356) (lf 14429905047)) (node (lf 12953526453) (lf 9150368781461153497132) (lf 12953526453) (lf 12953526453)) (node (lf 972895731106496662) (lf 138552156323916) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13724918087124272316468) (lf 8560226073697495678984) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15503581351) (lf 918833290969448500) (lf 15839133804) (lf 15503581351)) (node (lf 175926223011896) (lf 98967723868206) (lf 175926223011896) (lf 175926223011896)) (node (lf 876645) (lf 16845438984) (lf 876645) (lf 876645)) (node (lf 136905775554745) (lf 8560117989505461846028) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 8560036929110215540756) (lf 11074117765)) (node (lf 131403519221927) (lf 16643981379) (lf 129756868477016) (lf 131403519221927)) (node (lf 128107132035209) (lf 9371864822732938641460) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 1130517868833275972) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 7674674279463350894614) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 918834384642424848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418129) (lf 109964048269376) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 7674512142180183867400) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933621256) (lf 548880) (lf 134151425392676) (lf 1261056277933621256)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 136903762043081) (lf 9372081008709192351820) (lf 136903762043081) (lf 136903762043081)) (node (lf 69827109511283) (lf 792711609138135052) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12416589989) (lf 864791194952532022) (lf 9076689898154307928120) (lf 12416589989)) (node (lf 11953940561512800755778) (lf 9371810776238875213870) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990819) (lf 1130494775867523092) (lf 1990819) (lf 1990819)) (node (lf 1007731) (lf 114358605185036) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 9002839851673342902292) (lf 4765048839)) (node (lf 16174686383) (lf 1080987066810892384) (lf 16174686383) (lf 16174686383)) (node (lf 44535388921869) (lf 9150666023434607001652) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 114359276273686) (lf 1225023080250851336)) (node (lf 101717107957911) (lf 1008916274136809488) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 139650862661696) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 6789140484234552836104) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 417827) (lf 810742501865848876) (lf 108862791794726) (lf 417827)) (node (lf 8389107757) (lf 9371846803936382615596) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 8855446079352376918102) (lf 2056413) (lf 2056413)) (node (lf 140204444672215) (lf 9076464693983683182604) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1400875) (lf 1135014320695902262) (lf 135252279214136) (lf 1400875)) (node (lf 12027736550504384708614) (lf 131953073193006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1130511268676403222) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 82472901722126) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 7969930266636251168782) (lf 1335429)) (node (lf 95119232770189) (lf 963880284506996808) (lf 134153572876356) (lf 95119232770189)) (node (lf 44535120437257) (lf 100067638165556) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3506497) (lf 9003056024455457079316) (lf 9597722763)) (node (lf 31339638579237) (lf 900814488306286608) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 9298059833138968330294) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1130538762775740532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12080816260) (lf 3449251) (lf 1071953479344177188) (lf 12080816260)) (node (lf 4362543159) (lf 1135039055815114768) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 8855401035659521736776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692565637) (lf 878300895061114926) (lf 972886382975057990) (lf 125905692565637)) (node (lf 12819292335) (lf 9150593961442522431532) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393817) (lf 91268860657676) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 6125057704176870785044) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 1135019269370642508) (lf 8707836094666878156880) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 109963242962996) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 1130511270958104632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835723) (lf 3260747) (lf 90170020102166) (lf 112711552835723)) (node (lf 134702322573461) (lf 1144009971319816208) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040648847) (lf 9371909859828724056118) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 792711608869699592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825393685) (lf 3506559) (lf 7969885242734605287460) (lf 3825393685)) (node (lf 1116998273120780468) (lf 7084360466799689891884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 8560262102494514708488) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 127005875364007) (lf 12080144436) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 12953559217) (lf 7084369475098456277038) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 136905641238745) (lf 7674728317161321299980) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 891809493175287828) (lf 13221798021)) (node (lf 131403384971407) (lf 16912449603) (lf 129757942218856) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 136351522422836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712081641) (lf 1130534361507938372) (lf 16712081641) (lf 16712081641))) (node (node (lf 1171595) (lf 3375457) (lf 9076626829067826954262) (lf 1171595)) (node (lf 65424767508531) (lf 1116992771199516688) (lf 65424767508531) (lf 65424767508531)) (node (lf 62128917192721) (lf 9371846814931498893376) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 9076464691784659927048) (lf 17114718439) (lf 17114718439))) (node (node (lf 156136825651212) (lf 123156241842192) (lf 936845490657034278) (lf 156136825651212)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 136354006221000) (lf 138552827412566) (lf 136354006221000) (lf 136354006221000)) (node (lf 69827109511223) (lf 78074720927756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15637880997) (lf 12214362166) (lf 8707800052675719594040) (lf 15637880997)) (node (lf 125907840344261) (lf 9150485876150976970798) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1130504671472320532) (lf 7852597349) (lf 7852597349)) (node (lf 2056427) (lf 118756651761676) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 7969876226739257507860) (lf 13355786375)) (node (lf 132504104607917) (lf 1135030259721961507) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132727140365) (lf 9372062981116543303732) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722662957) (lf 16846028880) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3422724115) (lf 3342697) (lf 129752439291926) (lf 3422724115)) (node (lf 135802102669479) (lf 1144024264971190288) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898653896) (lf 9298239982621621616704) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107185) (lf 91268592222216) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1466531) (lf 918828887084204067) (lf 118758396592166) (lf 1466531)) (node (lf 16980123837) (lf 8855355984270085161004) (lf 16980123837) (lf 16980123837)) (node (lf 137453719142602) (lf 9372026971011221946454) (lf 137453719142602) (lf 137453719142602)) (node (lf 136905775308983) (lf 7305586270103599759372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745468587) (lf 918839888039215168) (lf 8707755023276515573828) (lf 11745468587)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902398014) (lf 7231862345302922264590) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8560262105793049591822) (lf 1335431)) (node (lf 97318390243469) (lf 1144024269602144328) (lf 8707800060372300988486) (lf 97318390243469)) (node (lf 57730333810761) (lf 9297978767246163886132) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 16845684774) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3195205) (lf 134150351650836) (lf 13624500363)) (node (lf 31339638464533) (lf 1116987273641295888) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 8265060179407863906358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 5460866824533992112136) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838659591) (lf 3375485) (lf 7305739405685070168100) (lf 5838659591)) (node (lf 8120639541) (lf 1144052852273938448) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 9150666034429723279432) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724199943) (lf 918829992434565166) (lf 1062963873080770640) (lf 30239724199943)) (node (lf 17114325167) (lf 9298239971626505338924) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 1130512367248523272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440164409) (lf 972874285931233292) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 7305649324896429572116) (lf 2483200005)) (node (lf 61026049810471) (lf 14362894422) (lf 9076843033735778336848) (lf 61026049810471)) (node (lf 119311039013061) (lf 9298059832039456702516) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 1130531062167699512) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891447050372) (lf 3178833) (lf 91269531746326) (lf 918828891447050372)) (node (lf 134702591025317) (lf 918833285130780688) (lf 134702591025317) (lf 134702591025317)) (node (lf 130855843971214) (lf 9371954895824997842998) (lf 130855843971214) (lf 130855843971214)) (node (lf 69826438291503) (lf 8559928836122088685576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5973155863) (lf 107214061027344) (lf 8560262117887677497380) (lf 5973155863)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 9150593979034708475980) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 9076842994153359736840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11208532105) (lf 1008905283517022260) (lf 8707746009480191049784) (lf 11208532105)) (node (lf 581699) (lf 7896026214343152943150) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 9396248588) (lf 1925351) (lf 1925351)) (node (lf 1121531563521933528) (lf 7674737324360576057356) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1062946279015677972) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 17047249022) (lf 130857722298476) (lf 8781442908838841073806)) (node (lf 12175328511995280900106) (lf 8855401024664405458996) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 1130517868967493702) (lf 7449976939) (lf 7449976939))) (node (node (lf 1433743) (lf 3490145) (lf 107762206408726) (lf 1433743)) (node (lf 30239992635415) (lf 918839882200645648) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078722576) (lf 9150503900445091135552) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9372026984762366017710) (lf 792716006916276232) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1564815) (lf 136350381572112) (lf 7674674288259443916838) (lf 1564815)) (node (lf 4362575925) (lf 9150449846254446313516) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 138553498501216) (lf 761939) (lf 761939)) (node (lf 69826975162455) (lf 792714907673067532) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15637815433) (lf 1008906383028650038) (lf 8560262128882793775160) (lf 15637815433)) (node (lf 918844288368394372) (lf 7896125293534955274286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 1130533258775068692) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 130851279847436) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 7969885233938512265236) (lf 11208417415)) (node (lf 3691421747) (lf 1135039060579942512) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 105565330604086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429613) (lf 1130537661385048152) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013723795) (lf 3342703) (lf 792724804888477732) (lf 12013723795)) (node (lf 135802505322663) (lf 1117004865827602448) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 112163608428616) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 936845488643768328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773348927599370608674) (lf 11543273516) (lf 882806693846089784) (lf 10773348927599370608674)) (node (lf 1135012671898681516) (lf 117659287601196) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 794717) (lf 9150666047623862812768) (lf 794717) (lf 794717)) (node (lf 140204310323415) (lf 82472767504396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8633859947400709554314) (lf 13087801408) (lf 8707800059272789360708) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 9371909855430677545006) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455)) (node (lf 140204511772910) (lf 8781388847497343172622) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 135249460641806) (lf 1597579)) (node (lf 130304007577741) (lf 963882481382768716) (lf 8781623065464292442182) (lf 130304007577741)) (node (lf 99135164195684672269221896) (lf 105565196386356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 138002669371472) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626571) (lf 3162439) (lf 6789140491931134230550) (lf 42332338626571)) (node (lf 93089501971846011145191444) (lf 819750793317302288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730827) (lf 9371864823832450269238) (lf 16040730827) (lf 16040730827)) (node (lf 9298240007368016167116) (lf 792710509358055432) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642899) (lf 3473789) (lf 8781478931584518651940) (lf 14429642899)) (node (lf 136901614297269) (lf 95669054717996) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116164807) (lf 117661435084876) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 7969885227341442498568) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10847144912192639614982) (lf 1135002774548742190) (lf 1044953872617767000) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 9372080991117006307372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130533257969762312) (lf 15101305041) (lf 15101305041)) (node (lf 13872496543863466033208) (lf 11812306956) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 90169885884436) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 16107044931) (lf 134154378182736) (lf 11142328850567594852390)) (node (lf 119310502109321) (lf 8265060178308352278580) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 1130538758749208632) (lf 15638257865) (lf 15638257865))) (node (node (lf 25839664226315) (lf 3342675) (lf 1044931880640380950) (lf 25839664226315)) (node (lf 134702322458773) (lf 1135006070465789968) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 9298276005921082507318) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 792714907404632072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5973155849) (lf 109964249595920) (lf 8781695104366632828964) (lf 5973155849)) (node (lf 1564861) (lf 9297969755648862617644) (lf 1564861) (lf 1564861)) (node (lf 8120967257) (lf 9298239989218691383372) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004498612) (lf 134149546344456) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15637815463) (lf 1080971125033140276) (lf 7969885253729721565240) (lf 15637815463)) (node (lf 1630403) (lf 9371765740242601426990) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130522263255973902) (lf 1990891) (lf 1990891)) (node (lf 1121531562716496056) (lf 7969930265536739541004) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 7305739396888977145876) (lf 2617368583)) (node (lf 11879702701) (lf 1135024764781297750) (lf 135256305746036) (lf 11879702701)) (node (lf 1925323) (lf 8855446060660679245876) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3228003) (lf 108861718052886) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 1135012667535654928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 123158187999296) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 7674521149379438624776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1335331) (lf 139648916504592) (lf 7674728331454972461094) (lf 1335331)) (node (lf 4094074925) (lf 109962706092076) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 139654083887216) (lf 1007711) (lf 1007711)) (node (lf 140204444672243) (lf 7674512144379207122956) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044931881714614408) (lf 1116992774085738550) (lf 127555697705016) (lf 1044931881714614408)) (node (lf 1630279) (lf 9298077843139431333934) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 16845537300) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703836) (lf 792714907807285262) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1140924423) (lf 3473723) (lf 8707800032884510294036) (lf 1140924423)) (node (lf 12282405043) (lf 1135043458626453624) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 9298023804341949300790) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1130538761970434152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3482023) (lf 7969741127546529169444) (lf 1220629)) (node (lf 9076653869361651925142) (lf 15033171984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 9298077857433082495048) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 7231952413996934955016) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12148121765) (lf 1080958479508570156) (lf 1062950678941237304) (lf 12148121765)) (node (lf 8523358271) (lf 138550008840236) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363734) (lf 7231862344203410636812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11068316684945203691532) (lf 1116998271643877440) (lf 8560262135479863541828) (lf 11068316684945203691532)) (node (lf 48933703852103) (lf 9371954891426951331886) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 1130531060825522212) (lf 7047274535) (lf 7047274535)) (node (lf 1148555360443678910) (lf 936845489046421518) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 101164599672846) (lf 1106053)) (node (lf 97318390292645) (lf 13423108168) (lf 127556503011396) (lf 97318390292645)) (node (lf 57729259986953) (lf 9372080992216517935150) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 3408193) (lf 118757188632596) (lf 13490004101)) (node (lf 16308920467) (lf 810742494416699408) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 8265042165009354391606) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10000416900) (lf 3252619) (lf 891809494249029668) (lf 10000416900)) (node (lf 35737953558581) (lf 1117015860944044048) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 138551887888456) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085497268139327664) (lf 9076626821371245559816) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15369281669) (lf 1135014320024813612) (lf 1044942877501489220) (lf 15369281669)) (node (lf 12953575599) (lf 9298122878036193493036) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 9372081032898448162936) (lf 8523620447) (lf 8523620447)) (node (lf 9372058511608756486326) (lf 9076536751577721241612) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 872488965) (lf 3408145) (lf 8559964871516177481748) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1080976073842098252) (lf 134153707094086) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 9298023803242437673012) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 138005085290612) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3342663) (lf 8781388851895389683734) (lf 42334217707533)) (node (lf 134702591025331) (lf 1080959575597105168) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040681671) (lf 139650191573046) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007367613317292) (lf 8559919828922833928200) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145159) (lf 3408255) (lf 7969876235535350530084) (lf 118209782145159)) (node (lf 136902151184565) (lf 9297942734051098345516) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108004270019068054) (lf 139651667968076) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13724936101522781798452) (lf 9002947931467330224136) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282290311) (lf 918841538447507508) (lf 15973351534) (lf 12282290311)) (node (lf 12953575609) (lf 7896017207143898185774) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 666609718919331852) (lf 876647) (lf 876647)) (node (lf 136905775456473) (lf 8707691942095406694412) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 91269397528596) (lf 13221601413)) (node (lf 131403519221903) (lf 16644595832) (lf 130856380121176) (lf 131403519221903)) (node (lf 128107668906121) (lf 117659824472116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016101) (lf 1130522266879852612) (lf 16712016101) (lf 16712016101))) (node (node (lf 1215997189231337482) (lf 3490139) (lf 7969822184643240591382) (lf 1215997189231337482)) (node (lf 9002857884217955877012) (lf 12214255632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192777) (lf 8855337980866691924032) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 7969660047360073564168) (lf 17114718443) (lf 17114718443))) (node (node (lf 156134677839884) (lf 1597456) (lf 135250937036836) (lf 156134677839884)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 136904298930377) (lf 123159664394326) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440377431) (lf 6789041407241773760524) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 11879620745) (lf 900827140072210486) (lf 108863999754296) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 96766956363796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072827) (lf 8560262104693537964044) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 101165002326036) (lf 9597689991)) (node (lf 132504104607919) (lf 1080987063388209219) (lf 132504104607919) (lf 132504104607919)) (node (lf 51132727140421) (lf 9298239976024551850036) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930667) (lf 1130533262801600592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023080250834952) (lf 3211625) (lf 118757322850326) (lf 1225023080250834952)) (node (lf 135802102669491) (lf 1080973869248479248) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 9150548936441364922432) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921232) (lf 7969732104954111623176) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1351843) (lf 819749701120606252) (lf 114360350015526) (lf 1351843)) (node (lf 1024061) (lf 112161729380396) (lf 1024061) (lf 1024061)) (node (lf 1728715) (lf 9298167937122211463254) (lf 1728715) (lf 1728715)) (node (lf 140204444672183) (lf 81373255860236) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154485291) (lf 1144014371850010678) (lf 7674737355146901635140) (lf 3154485291)) (node (lf 14430052551) (lf 136351119769646) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 1130512368188047382) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 6125057700878335901710) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8560226076996030562318) (lf 1597573)) (node (lf 130303739125925) (lf 1080973874818842696) (lf 135253084520516) (lf 130303739125925)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3522881) (lf 127553281785876) (lf 11476770955)) (node (lf 31339638579221) (lf 918828887084204048) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 9371846809433940754486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 16846323828) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3539321) (lf 1098975077108449316) (lf 1237015)) (node (lf 66524816023607) (lf 1144046255204073488) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215052822) (lf 9371909869724328706120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 7969876220142187741192) (lf 16443662547) (lf 16443662547))) (node (node (lf 125906229436549) (lf 819750800632234030) (lf 1044943977013116998) (lf 125906229436549)) (node (lf 1564855) (lf 9298167914032467279916) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600517712) (lf 138000521560072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440393785) (lf 828759097855115276) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 792723704303091732) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 1144026466477916236) (lf 8781623070961850581072) (lf 8707709976289488437388)) (node (lf 128107668906183) (lf 8265042163909842763828) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196222757368004680) (lf 1130512370469748792) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835717) (lf 3391821) (lf 6789149499130388987926) (lf 112711552835717)) (node (lf 103916265447589) (lf 819754091852234768) (lf 103916265447589) (lf 103916265447589)) (node (lf 130855844004038) (lf 8855446061760190873654) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129856897071) (lf 6789041405042750504968) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972877333) (lf 3539327) (lf 8560181053094384680996) (lf 5972877333)) (node (lf 516157) (lf 7379508371979579588652) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 9298122895628379537484) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028069) (lf 118756383326216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8486322024707295297670) (lf 13087703092) (lf 7674728341350577111096) (lf 8486322024707295297670)) (node (lf 12953526449) (lf 7379517380278345973806) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 1130517865075179532) (lf 1990885) (lf 1990885)) (node (lf 136905641238713) (lf 7969876222341210996748) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 936845489449074708) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 16913031292) (lf 130857453863016) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 138550545711156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 1130537660042870852) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745222795) (lf 3408225) (lf 101165136543766) (lf 11745222795)) (node (lf 31339772698647) (lf 1135007169977434128) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078755400) (lf 112163071557696) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 81372987424776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1279072875734794252) (lf 123158389325840) (lf 11812519974) (lf 1279072875734794252)) (node (lf 2056363) (lf 7527136367765052981292) (lf 2056363) (lf 2056363)) (node (lf 1117015867454570696) (lf 139652339056726) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440148023) (lf 5534689831825006821388) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637717129) (lf 13087719478) (lf 9002947957855609290808) (lf 15637717129)) (node (lf 112713432342661) (lf 9298059828740921819182) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 16174817457) (lf 1135030259721961539) (lf 16174817457) (lf 16174817457)) (node (lf 59928820162573) (lf 9372080995515052818484) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 1130531064315183192) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3244397) (lf 130851950936086) (lf 10134659219)) (node (lf 135802102669463) (lf 13690830864) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718232147) (lf 9372026958916594040896) (lf 7718232147) (lf 7718232147)) (node (lf 132507192074449) (lf 828759097586679816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1351717) (lf 918828892922937388) (lf 129753513033766) (lf 1351717)) (node (lf 12685058221) (lf 9150503889449974857772) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 9298276023513268551766) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 7674521151578461880332) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611234443) (lf 918841539252813888) (lf 108864805060676) (lf 11611234443)) (node (lf 14430036103) (lf 8855401021365870575662) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 1130533258909286422) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544365527102) (lf 7305649321597894688782) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 118756785979406) (lf 1597575)) (node (lf 130304007577765) (lf 13691543628) (lf 114362497499206) (lf 130304007577765)) (node (lf 48933703852041) (lf 9371765743541136310324) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 138001058758712) (lf 16040911015) (lf 16040911015))) (node (node (lf 909820592747806859) (lf 3227973) (lf 135249863294996) (lf 909820592747806859)) (node (lf 64325255864357) (lf 1135001672419213328) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 8855355989767643299894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 5534653800828964536328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838921751) (lf 3391869) (lf 7969822192339821985828) (lf 5838921751)) (node (lf 8120705081) (lf 6715398563727063498796) (lf 8120705081) (lf 8120705081)) (node (lf 135804250415303) (lf 9372026963314640552008) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 9076680864566774104072) (lf 16309182643) (lf 16309182643))) (node (node (lf 56628540203047) (lf 918841538044854318) (lf 1071971072335528016) (lf 56628540203047)) (node (lf 2089151) (lf 9372026947921477763116) (lf 2089151) (lf 2089151)) (node (lf 1585320401323098192) (lf 1130517864806744072) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528306077785) (lf 1044931879969292300) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 7969732111551181389844) (lf 4630683653)) (node (lf 34637770711055) (lf 15033172035) (lf 127557308317776) (lf 34637770711055)) (node (lf 128107132035269) (lf 9371846808334429126708) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 1130533261190987832) (lf 16175145191) (lf 16175145191))) (node (node (lf 112161729912970) (lf 3211601) (lf 828759098526203926) (lf 112161729912970)) (node (lf 134702591025301) (lf 12080021520) (lf 134702591025301) (lf 134702591025301)) (node (lf 130855441318030) (lf 9150666024534118629430) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503521126143666995246) (lf 9076437670186895654920) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825377289) (lf 98966985670672) (lf 8707836070477622345764) (lf 3825377289)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 8120901719) (lf 9298167931624653324364) (lf 8120901719) (lf 8120901719)) (node (lf 1135043461982863588) (lf 127552476479496) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15637733541) (lf 1008905279020490804) (lf 8781532985775163473976) (lf 15637733541)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 16845471756) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933496) (lf 7969885229540465754124) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1098975076034707476) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 1080981571400237142) (lf 134156257230956) (lf 8781505959783715651726)) (node (lf 1679563) (lf 9150548929844295155764) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1130522267014070342) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3514795) (lf 7674737329858134196246) (lf 9346855575561)) (node (lf 65424633258023) (lf 12885426192) (lf 65424633258023) (lf 65424633258023)) (node (lf 101553901350691461164236816) (lf 9298077853035035983936) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 6789077433839769534472) (lf 1974385) (lf 1974385))) (node (node (lf 12751913102) (lf 136352529055760) (lf 8560118003799113007142) (lf 12751913102)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 139653010145376) (lf 761931) (lf 761931)) (node (lf 69826975162423) (lf 6789068428839538032652) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15637880969) (lf 1080963977066709046) (lf 118759604551736) (lf 15637880969)) (node (lf 8412634141899923931268) (lf 8265060175009817395246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1130534358286712852) (lf 7315693605) (lf 7315693605)) (node (lf 114852565098911132447113276) (lf 134149814779916) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 8560181044298291658772) (lf 13355901063)) (node (lf 3691405331) (lf 1144046257687216240) (lf 3691405331) (lf 3691405331)) (node (lf 100344827885064449117683724) (lf 7896071254737473241142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1130538760896692312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3375473) (lf 6789149506826970382372) (lf 14161207443)) (node (lf 135801968320663) (lf 1135019264605519888) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 8265060189303468556360) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 972874285662797832) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10773348923200854310916) (lf 13087637548) (lf 891813893100847160) (lf 10773348923200854310916)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9298240000213807661152) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 6125057699778824273932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1417261) (lf 963875884313002048) (lf 9002947964452679057476) (lf 1417261)) (node (lf 48933166964805) (lf 8855446057362144362542) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 16845553686) (lf 7449944167) (lf 7449944167)) (node (lf 1148555360443678910) (lf 9002749776382260445198) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 792716007721582612) (lf 1335443)) (node (lf 130304812884133) (lf 1008918477656555596) (lf 118760544075846) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 7896071253637961613364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 138003206242392) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3020005387) (lf 3211591) (lf 7231862349700968775702) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 864786790262095888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027415695) (lf 123157516910646) (lf 14027415695) (lf 14027415695)) (node (lf 9298240007368016167084) (lf 6789032397843495747592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 3506557) (lf 9002839860469435924516) (lf 118209782145171)) (node (lf 12953526455) (lf 7895990184446622285868) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 123158993305676) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306159669) (lf 8560181037701221892104) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88859811120685952352403462) (lf 1135014320159031342) (lf 1062968271127281752) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 6715425586424339398702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101272273) (lf 1130534357481406472) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543862660726840) (lf 7231952416195958210572) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 792724803814735892) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 16107724912) (lf 135253889826896) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 8855355988668131672116) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 12349038648) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 25839664226311) (lf 3359063) (lf 11812388886) (lf 25839664226311)) (node (lf 6936804533563976614036) (lf 1144013269854748688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 9372062982216054931510) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 6789068426640514777096) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261038683465875464) (lf 112155286855696) (lf 9076843009546522525732) (lf 1261038683465875464)) (node (lf 1548467) (lf 9371756731943835041836) (lf 1548467) (lf 1548467)) (node (lf 8120901705) (lf 9372026965513663807564) (lf 8120901705) (lf 8120901705)) (node (lf 1135041812513980596) (lf 135249057988616) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416508041) (lf 1116991674574110772) (lf 8560181064089500958776) (lf 12416508041)) (node (lf 1663171) (lf 7379562416274619760686) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 16845488142) (lf 1925315) (lf 1925315)) (node (lf 1121530463204868280) (lf 8560226075896518934540) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 7674674278363839266836) (lf 4764852231)) (node (lf 106114751783085) (lf 1144031964036055126) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663115) (lf 9150593965840568942644) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224988445433233416) (lf 3260771) (lf 7969930271034297679894) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 918844280247222288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 131954281152576) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 7969669054559328321544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 139651063988240) (lf 107763280150566) (lf 303139)) (node (lf 499765) (lf 8855337969871575646252) (lf 499765) (lf 499765)) (node (lf 12765696389844770111562) (lf 138555109113976) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775538391) (lf 7969660049559096819724) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1044936279761125512) (lf 1116992771199623222) (lf 129754720993336) (lf 1044936279761125512)) (node (lf 12027736550504451858498) (lf 9371864819434403758126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 1130494776001740822) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054703804) (lf 7674512145478718750734) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1140924421) (lf 3506491) (lf 9002947938064399990804) (lf 1140924421)) (node (lf 12148170899) (lf 1144050655733727352) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 9371810780636921724982) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 16846225512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 172051) (lf 3539313) (lf 8560036937906308562980) (lf 172051)) (node (lf 9076626847213796245654) (lf 16107044880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 9371864833728054919240) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919587504) (lf 7305739390291907379208) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11611185285) (lf 1080971124496269356) (lf 12349472824) (lf 11611185285)) (node (lf 4228309039) (lf 139649520484396) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 9372081019704308629600) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 7305649320498383061004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11068532865973856059428) (lf 1135012670153392192) (lf 8707836088069808390212) (lf 11068532865973856059428)) (node (lf 57729796874311) (lf 9298239972726016966702) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 16845668388) (lf 7986864231) (lf 7986864231)) (node (lf 3162371) (lf 972874286065451022) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f6e21d83d8a7b30b2c27e8782a7af22949e5819aa7ab220c453884ca7a7010c99a53d1876a181428183e291db23b442d5289800e005c9444219843208241a853cfa59e227a9e6c0070026041a9e5c8cb10b14df69be8892a79316f436a53c7843a123405a53c58b9618ba9e1d3bd0c5d4f0631793bf87c24ef69a288e4a77716f439b53b9876617641e446c98efe1b242e3534d877a109c9a653b78e1a17b42e353b58bda4d3a9d9c3bb25114ec60219368a75f0b649d048ed910623b431553ad8c0a14241f1481d91962072180c61900da0fc217fc2ff068a0c0299cc15f26714e860b093a0a75704a40058088a7530584168819d26aa18c2060c0c1274f215c411c90710454e962e185b7274714641f853a18bfa01840ce48318e1a1e943c142c991e620c2162c2c9067e0b129cfc3e70a454e7636087f4a5bf0e5496f4f999f32309c1b28b2c9f330d6c1aa835716791d0622b84b08e773e5c7c986dd1f311a9e3a085af0e751a8e35385ad0d454e6e272857d09314e663e08577014e4cbc33b8203272f2474430c8fd10c14e563908ce2a72717ec31753918be206429c7c08d01614e363868738a71717b439c538985d20b9c1a841af871e0e4c0d75387871a0be29c2c5ab0b5a1b52917d22f24561b649165281847e1f0c9405383910623b29c0c2ad02094dfe2f492baa6fb244444e83e082ef057c01881fb02ed4dee077810aa6f3195c3524785811a02d23c0c7810b6e1e129bbc16926eb186c0d7447b870e11ea9b9c3bb0afa0f6a440c33b112222029b8c2df125221de4868876a6df0eec2f883daa6db089c11781ef01654dae3bf877d05ee14929b4c08d01654d9e0b581ef00454d4e02c9352a6cb0b440ce484d8c120f861da83e08e4f0ed403283e282f7176c0bd8727109a240e4798902a6c709f41a853618096041a9afc1690c2e171a9aed28510314d6e07b851509f54d6655b872116052126041884926af244c40d5355a50a239245dc8cb117522d69a288b4a6a70ed41f08083113a244440c535183da094293dc7c124f54d3e1dd843d269b01041ec4c718b8e1f2c389856c923710ec329491786220c5c638480d922e203446785909217246c3ce880f901e242a1e3c3b3078d4d2e01880391eb14d261da83dea68f211c9a2c91111394d0e0af8176a68301a404447d18f821f4299dc7cb26754cfe1d985cf08160f1a99ec20b06a14cee387856ca6730a542e8803502f14cde2e7840f0c5d4cd6077810681730e5c3fd40b7816e002405c532ba6561642999c7c90ef21fe2990c38b26414c3e1bd930ea6631f0c3a587e8a65f0d9433b87d4a65b164c995c3a10aaf235446b888c88f707b412f825688ef11dc2ab847aa65315dc337927aa64f1f241c587fa8fc716043f1532588ba1f3436387fb068e198a086c7c70fc21f8c38685e70b8d0426084800b02194c8e02583d4900713dc2518524900300144018800a6431f243ae87f8a63f164c3f7931da4ea233241bc90d106d4c6e1ca87f6a633178c1e953178ba205da214c3bd08514c5628b83f0a6270a141a8442b877a10ac30783f0a62309f417d530f86b60e82986c37106e60642985c91111c94c260778128a60f0eec1ed84d907b14c162f4848907b52416980862e900f201c48253038936147c2b65301a5f6239a97fc5f1009a0f5a97ec8cb11314bee4898848a5f31c343c144298a3210a41f852f781e20d42428c0ef00920af4085480b9016214297ac57d08ae136c24852f189464bc2979c5eb0d414bc625082568ffb1f240d786170c361ff2977c169035d4bb60f6825d04ad4bae36992e981aa095a973c5bd0e714b9606a81ed04ad4b8e06a84b2a5c34b2c2c952df8f921b4c3fd52dd82d218740d752db8afa139424852d986d60ec2477c90711dd4b5e3868736a5ab15fc969c37125a31f1c3f152cf9226225245fc925117d4b3641e88ce90bf246442f52cba4ee233a460c8d711814b2613183b0a58f2264465884ea58b0dac95552c390e2243441f47f78f921fda960c62f257f225448988e6a57b1c841b087d2a577195c34f48f791ee1b8a491c871121a246a436c923124a21b295cc1ed04a54ade3068652a56b07b434c8181044d4ace2d5877ea56349a448f52af8132199495548fb8c261dfa47bc923124a23da408c81111f54a661b19298a5470d7c95152ad82d605b41a852ab83da08aa954c8531222224a953c45b0ad94a963e383730d361f92945c7c125154a8e3e0857b0e421f4a946c37925194a86443883d923220f2416d2910739204e409882ca53f05f41b7822490df2464437529d877e0f042b65279a4f21b9a94dc67104054a662bd86710fa94a5e13e929583da0dbc1a852938af6052a948d277110d205e40b88bf0a194a3e1bd8379175d4a3613a82dea51715ec3e952898bda0f62943c847250b2444429488f925e0e7440ac815111d4a0694087eea50708fc940c92b10cf23f4433527f847e23dc432c92510c949f60c181dea4f71b8c3ea927991f249de48c8916a4eb24944915273813208aa938c36f044d49be1d0926d92462494442526b86b20e84051888d029a49a64098842a4cf028c0a6926581c6498e41e8919104d0e961d28b6f014a2a521d2c0a301562bd21d1c3a5065e0e8a2cbc57506b2052a2cac5970aa61652930c30d06f20e8a92fc45d095d) (ReplayFast.packedGroup 6 0x4f5c897840b224951ae1f8936f0bea512c02e942328d3215ca33c823018551967c1840b1ef9518e20a840922515186a2f85cf006e4e9e47392cf284d44367f490f5221a3de402e93a6a8bf173c316545d8c2a0fc2a2dc6dd04722f2aa2cd11907fe4452a2bcff307fe3fbaa2ac78b0c55514e88383ff221551467f9840b1fd9512e87f840b21f150e6885840b220950ae42693cba7964f72a0ec46b267d500e3df870d0f794f5e1ff83f522511e563ca879b227d40be09d902ea76f44b409d9034a75b191c3d387ad0e32171a9d5c56709614ea62f18912a74f022c11c80c5274e066a9c0d381225a0ffc89a532fa65e44b41fa9126a65f10241fe912481833fcc87f8f83265e44f402e808b047203040cf5399a0720ffc81a5381882a0ff4897536f8c3a0fc29b5c60f07e14cc632f86d4a65f43fc89782d1282644fa994c563096122662f38898a62f4a74a1546c98c261b2295ec61b26d54ad603793aaa53717f49d4417b82be05ea94cc7c12651499e1b19266a51b010ca2549258bfa50e248dc60127ad24661b29398922301349b747fd82d21ff2486c3652535241e1dd945091fb100ca0e475b85a21d6a479c3bb276d238e03293ac91c30194a0148df81e24e0246ec15f262d235e3e0932e91ab162499848cb8bc6246a3ebc7c10fad05d60af817482e7057c0b9417982be05e21e2c3b307890f2e1d983ca91930c1c946419f82c2067a1f1c3b507c5066e0b0819a833305840cc47eb8f861faa3f8c7c30fe11fb63e187ec8fd31f0c3f448c784ba4ad2462c7c1253122463e092bc8fa71f043e943e5876a0f923eac7c10fa91fbe3e187ee8793103c1e4484591222112417c891105d21f646b887c9167235c46a488391ae22ca41cc8d7107109ee441827a9013220c40448259106209240fc883103d20164658804914b232c45248b191fa22c2455c8fd115520ae47e882a915324344544871921a21c243dc91910f521a648c8868915f2464457487f924a21fa43ac92510e91ffe47987fe9173241c45c4005922200122d4c8e30b51230e47085a8917b237c2d448ad91ba16a22afc8c90abd21fe461855e90fb231c2af487b918a157a279c8bd09e511564568454867721fc19d486b90fa0cea434c87b067509ee435827a8fff21a413d40058ffe0012402c805000920264048004a7e3017c9f853a580ee4e929eec06527b90c061de8300835f05a40d7539182ce4e420bbc5d702ed4d6e1e0935aa73b1f249ce484d80ca21329a5c03526951f8e3e387e2a6470eec991530d82ce4c32982c3bb26094c661dd9318885301dc21447198f961c620fac16b03e91fd63e487f48ff31f243fc47fb8f921fea0c8c16703210f561dd83d487b70eec1ed46638f9a198a3f0c7c70fc11f7e3e387de8fbb1f1c3ee43f1877a0fc2144c16d051113ee1e084fa8fcb1f1c3f2528b86ce4a2a1ebc3bb07ad0f4e1dd83d2a8271864a09424382d6090a999c391266502e63e480b8a5bb01e496e52ff87764bfa952c5812549514624283d6a7870d2c1a382fa87bf17ec1da93c307bd50ee15d937aa86f103ca1d419d8bfa0584a1b819c845f0ab41a8422984520d04117544f8ac612caa26c6c50e010f2601b83c8a897041400c80b0a89317e4a1b93aea7cb10c41de851706014c2e32b869c90a717ec429930b27254a5e1c692969087210c19d88d710fd2276145810a90b7220c42d485382c20ed4429889d033a4f941f1544789fa04a2a22c03d2681510e22b8494a883019c044543f8cae497aa1ec6130cae171aa1dc037266e4afc1e454398f264d94a1bd3550c5d50d69de862ca5f31e8c97c54338ace14aaa18c457095d0f261d985cf07910f661dd83d8a85f0864058542da5420e6aa0cc3b5283150ae99d856d01ee13eaa14c1610472066aa13c3b3079150963d8854c85630ac4084542382c206729ffc1610bfa4ffa121c65b04854f5e0b093f104724f5aa10c0d701054dd603a816905ee4dd2a0fc5fb07c116962d2862ca83b17343cb9392a837033c01154198a0a0f8aa0bc5fb277d4e0e40f93830c5950569c1881ea6371b4c98d53a380ee4e8aa09c3bd00ee14841f843d980960f623adc0570c0e1e3c3ad531f8b0e4c7aa08c4570ad9503e2ec872491e3241c478540d87e6022247ac6b710b6220c47a540b8082022243cc92510f20ceaa04c36f058d501e386877ca80b177c32b86e90d41500e16793dc89170194077848b0251242601e80888eb74d94384875b1212216a9fdc06527f54f5603293d526c94fae3b6852892270eec1ec4895912a244c03293eaa80300ec04453ff859e06729fec5670a450a9615882a506a14fee9e893cb26c94fe622b84b2a6cb05849b253f78caa19ea9fac2b702114e8e30783bd27454fce2cd8550a74710bc9d153ad876a0b649d693dd27974f2c452448b85964f549ee447f891611fc2b6451d8a3a15b29ead3d510b54c561de860d085e4c529f8c60107c14fbe02180b28487090c105809103e94fb63ae85c6a67b1c441a842f585e20bd41a849099106242246dc91311b616a244cc69d0d421f6c99e4807900e22629f5c89f10994fa6021808f041202c29edc5e327b54f9e0b0805726cb181c9b253e589fa4f8e1658128a7b70eec9ed5357a6ae22529f0c02d27714f7e0b0860705b206729edc04b27b54f760b086090339)) (q (ReplayFast.packedGroup 6 0xb2c309885b0252066c00c80f501ee370e11893290e8215b405a865d04d608641cb86d489170744042808707e644cc245911521ee17ec426942b268a0b2c472812900324f1c571911a8917440421e8085010e0fcc899909f091644b4426942b268a0b2c472812900324f1c89b8ae38b961b7c316448b810a0fcc57182cb091604a2571c05d0f2b508c2d2c859114a2134898448b8f36021c1f9801901ea4f1c245884d268a23949e29142891737ec24543c9833e07440608085010e0fcc21884270b4a43dc88c8df92226445c02e85cf079203bc09482cb071e06743ca879705e6447ca1d93e906a10f2688c85fd222e444c818948b079250dc30c88930f121e5c942911f28461c3416587828b4b169489a813b27a640e22d2c5a521fa04ec9e9902c8b4b44ec02e813b2256169431948578afa123a2d2c2cb0252006407a80ef1b86122e0a9942e833f0744060808507e644cc2d28f431ef6122c7c4819f21f64df487c419f82c22b8c0cf83b32249067e045805d213e2b8c8928033033d122e1f98f43010a021c21e8f790276215c7bf8f7709163d4242bc0d901163df487d805f0bf6215c1f04f7d95c64cd49db4f7ba22a43dc5718f7a9ef344b487e8ae31f013d0e89790ff1f062b8e02e808b01b2213442bd467114116960e880c1010a0fcc8998431084e16947be80ef02520b2c7a1885721ee44645718f7a9e8743f47c0913515c701742fe88ed2552508a42bcf4310ae0364571946e90af3de487f8f8300ba022c01980c31042208c9678857078e168ca114f798f363e1c7bc8f769f0f173c47692cf11ce18bc2fe91009efb3e1c7be90f722323dec81d90310bfa03644769437112e14f445c84d09f0f0ecc87e90371f0244d40b0805d005e022c476889301fe00127bec13b205a3d4481c85fd11da173c3cd92c08b4b444c893813b206603bc09482cb0b493de602e86329e87516c2358ae380ba3e0c319c5cf0f3606722d2d12921f23df402e85fd284603640459468833f23b44499285000a508c07493e281831694a3585a5038644cc060819f0b4a18cc02d806b26de06fc0dd9107220604d48859103221217eca0083e11ef2227c9a292cf11ca23b488293b5221e23c62e687990c5d23b6019941c8c6706ec84d45a58b4a067c060863303ae23b484d9101291a440a476d47b220d18ce0ea85a58b4a18cc7f446b7822e0f8a319c5a51fe603040cf91331fc63f9c3198fef03a252347f5463380c201b4180945d1ff23fd436e929b03a23faa2d2d1110b4a030485681d1033e030489986330d6e00ec04480110e8202ca35bc0d928de3dfca468f7a8b4b01b41f885f528ba067c06091330b4a1adc036945d07e217d42d2805b06020bfca008089008223b406c946f1f063df47c3932f1ef523b6571811715851ade0e8806d011200ec7a1863395c6045ca3a8ac28b4b429484c90a700ba08e436e819b10ae4a1447888e50b4a1ada0cfd133033e18cc7f3806b26de070ca2b46338182067c7f191330c6623b4a3d910d27b63f6c0eb812d1fd523b6a2b8ff328a201b4180945d0bfa4ed47fc8ff51fee0b643c586dd0b9a23b49d0419f833e070c0cf806b26de44cc9eb80410e820f52854c0412143178c1eb49398d8a12d20cfc19f03aa44420cfc19f226624e40e89452a13f17f4304912e927344cc0cf93d70082030404490a1279a51640969398833f44cc060863300da4dac1f8819f0b5607449a79438833f0c04036936b28ba0fc42fa819f05fe50040448909004a0104a25946501b2022c49c80eb2072102c819419fa13a427c85290992156429ca3893b500ba1e4c36e8239033e42a494285cd11ca18aa319d1330c664e040ea94868c6718cca48c04100da0222a47c03727715236167942aa917444c8189119222e1e54a1b548984fe03eaa43d10907fa441aa42c60d0f42501aa41c28301f5427e852840b213d520601985fb283a51fe9e783e2a8fb115c248537d8bf6017c019937d2839518e45c8896a65f173c4924633a65e01b49b59463224e102c89a46318c66168c31851218bd2510a3cac79522421e4488c529b8f264a6aa3dc06d26d551e614380faa8ef1e0ca3ac38f02ad51ce22d8096a14342941ff90a092730174a398939213a0b64890547380ba24e4a38c2cf05a242aa49cc1611272508c4028858a8db11ac1e340c18182070c0ea934100d2002c09482cb28da4dac01d80412266441ca158fe728de516c3a08adea8db01a4060936b26820104899913107ea44aa886cfef07ea3fb27a1c0d91ef103069a0803b008200940058069226604a416580c1221a3fcc7f78f431fda5074449928527ba3f9ca35c1bb1fd14436060913300d24d04020803b001604a4165946b221a50aca37874128d951be06c8f7903763ddaa36c069059651aca15805f15be516c0dd910b0bf60f8445088230186022c7bc545b9eee11ac87c510d9efe036457040c1a26601a49a080410076002c09482cb28d60e3c01e802507ba0fc4a09936f28ba17d4259845701823fcc7a18ff51fda1b74a0e8f85a57e517a060c069059651ac06080d91f063ddc7c28f7d00ba508c36e935528bd030603482cb28d62b7c060903b03a2443281dd11308d63dea060c30501824f0c17d81db04b609f4559831302062b4c816903b04de516aa35d45128ca0364045946b27af) (q (ReplayFast.packedGroup 6 0x1544294551383520772a88c2bd2931543e1dd83bf091d5436344867d0b8d542e39687350b8d54262c39467263a1642a83c5b70b561cf2a82c68f092d540e2ba94f2a8cf0e04a3355018aea53cc9668590a9ff15d4a7994fda59a164aa7dc59501c653e641788d8840b159c2934201840a0ccc10054f7817612daa7ac4dd27f153ce1b180a3029953c68f98f2507f6484aa77c3f5081a3bfa43ec7c110f953b695484b0a9d70d5ca6254e98b7a1cfaa4cc5ef032109663b287f884ab09641a3825491af15c4a4c88d6a9cf068417f46c38d86539243ec87d0fa90bd617a81dea9cb0e543fd439d873a538e93687eca9c3095c0dc825aa9bf1c8468354dd8afe4b42a6dc573112153660f3891881f713dc07d54d786da4b42a6ac0ab0405534ea09936f05f5534622f8096a94b03f4a52541d8fc24b442f3941d0d414f262db93c8a99f15dc3ea54cd81e60f22a65d2a90a99242e485928aa99311e42ad858ca98f1ac43f554678b0e519aa62c1e704051f5e33b85770fad530e2bb88d6a9831cc43f054bf8d521fbaa5ec80511851a0634686810b8d49e62c49278a92b0df43f649238af6248a47cc8c10a1923de47b86e30ab6525447c54ad8afe0dcc1c892d10ff21fec34294aca9370dcca4d54bb82fa0afaa5cc6b10fdd52de13e82c2a96b17a4489487d90fa247a0d3c1a705f152ce94887d4a9630dcca57c57f0fc111ce4418472a93715fca4d54ad8c260432a55d2750fdd243e40a890ea4f31d2c3f647d1a4f21f42a54c3670af619943ea54a782fa0b02a52c71b0585528e07e82c4a9431ac447b543b8b5e50eaa4fc4c5253152763908c2ca9371a449685499923e22cc2c65497856e1a9a47bc8f70fdd52564578478a927184c3be548b8206052a491c27506c21c84448810312460a7aa43c2c70696089aa3dc347044d51c63a6925aa8df203c494546d8eb21fb2a35c11705bd51a61c094678e9a1fb2a32c27510f1516ea2d8474a8a3514409f545b91622102460c8c1125951663a187ec9107220c48f5457923a514e4588478a8a320f441a544b844a51260f8869ca87716f434e4eeb83420942769d43b1dd601940318ed29dd750ec77580611db550ee02a805700b242c2a1cc43328f550d6304819a849f01c412753ff898a4ffaa17c28b02f150862fe879b266d50762de873ca83321e442e8202a82b505431753ff912a0f1a44ec5dd11394fa61a893e38e220a229e3c81d26f94f0602383d4a76f108c489539988460f529c1c5ed07b54b062fd840700561744960538187221fe29bec02700a65082997c5f1265d4d7628c842326dd4be62f892f8a65f10d497cc04d12254b069c18082a55314442b64dc38bee370a8a0c59f0a9110de2f18437120d44fe02593b2920f011c483513d895215b289bc7b30b3e1542896c297225944be2ee83c6a21b180c01380d7221944b62ed8178a2530fec1f051278bba51b2892c601004e03749a9511f88b2198a88dc27d05f920662458818a21f011c9d4510d8472020c9ae819aa21713f42cf854ea20b0f1c95f862ca20301841679422a1ff00e41fc817926024e4a87dd03711cd43e61b792aaa15700e42ee9427052a429e44d880b02f142960339400a13f00fc044509b807e08a284cc5dd26864b1ca13503ba77a0f8a81bd2fb02f1227601c889d02f1126617580d525b9124e249856309311c063498700849f093c81ac61725dd3e167c288eca0670e3c17e503189f21c5407d502f85160422816c06328313fe630d8ff89ff71ca42e34ff985ee4be27fbc50521393fd6108865b1f013fce1c283b090d721844354fef8b2221ec4674fed891a0f6a7f4c27d057d030606091109fcf159c2594fe388ae117c0594fdb835e055a064c7870e1a1efa063d2bf0c61000e0648003018d03060dd80c09f0f17ec2e793c09f0716d434e4f81811e07d2314d2bf0c513dfe234933e89a7518c2694f7d8afa16827bdc457091d3de61c883509e8715fc3ee4dfd8bd21a726fdd3290b4137e693687ee85cb0b94094479580c24ffa0cfc5cf2891030606083f3010a067c223843303aa075c87a91072212440ca46942b21360b2c09480ef205d067e88880c107e607440cf879521fe4464a46912f03a24464218813522691e560cf81d101820fcc3ca8fe71fd601842fe93ff059e21644528df9285606747f7879b08623fc26fcc3f30b9a173c7fb8fed276a109c7f894191fdd1e560cf80c10f2a44026e1c3e10dba50d23cac1d12246016c1f993ff10b222944268135227610c4898419f833e3fea2d2c8e509174d14426419f833e42b21e4c71309f5067e0e880c1010a021c1f9819f0792122c2d28dfd225e43fc88c805f109a246c84f942b114e44f416582d110b604a489f819b003203d407b86131b8516968809133213e169488a9113109a173ca15889f268a0b2c96788e50252517c00c80ef0dbe40c488d8037043a3d0a2d2c05d0b4a04a416587948b4b017400c80f501de1694a119365059637e46fd884d268a239431785cf225537ee6fd9125206a173c01b862f11ce054c96782191e870f1c23080b49bf344c4426934511ca37e4a2f912a9bf31e2489986df1bf21e043e48397285d37e68a0821d0161122e1e4819f03a20304042808707e610f42458dfd225e43fc88c913500be4fec426891b213e50ac89f88a7227a) (ReplayFast.packedGroup 6 0x8b23fec7fd2c8a1fd2932c0a524c91ab60f586ad047d5a2e36087faad131a3c3f1568786b25612b42d5851a695a0e32887bead035784657567f87ce12d2b3ac6c52ce959f697c967b8ac2159c24b567982de0b12b3bc887074159d606a94f4ace705b4b18567188e246bab1bc6d32c6d59be3e681f106a159b61b7818b0e660b02ad4d5a90479204e40980e4acd75784590566983161ccc1625667abca2c82b32d5e51691591e0699646acc715ec3ea566184e621e211ac339046a0b72b2fc57b06ce59740a5541b81a2506ab2ed2b12515596e05195e529d753acb2cc8611081595e05d93a6acab561464a5653ab0a2f5ab28c7370585593e39b82c4ac9b4a841d0564b8cae089ab24c4fb0ad9591e06680228ffb4dd43fe8071274d591612787fd2c8701d40ab564181325662b1fcd752bc22e32b1ec34b06820b02a95c3bf2a5558ee1408718aac7558ca474a6594ca29a42e3563981760392b1bc3952c6b0354976563388ba198ab18c27f004558be1b79295255a0a042e3562d8176037aac8c3650af65644af2562b8e360b1aafdc7772bf5204e409888cac531c4c3c156278ace12ba22cc45908b607d2b12c04708a1588e022938eac43043c0c982e0ac3f4a841d1561d82fa0772b0dc64b0e0958661408350ac2f561468f56158b5e16ac3c15613abb60b1ab08c8ef1095583e1a892ad03e2171aaa8c3bf2aa1580e1b79602ac1b01d43fe560b803204a2b04c7130b8d581e03393a6ac0b03647ce4091812207d2b01c2272c030a8c1a855ff8e4a240c45e55fd854608b2afdc7710b8d575e33b95d68ecf1d9cad155f9814e038aafbc4d9092557d61bc882cabe720f4ac255f189b2510a48cc35b2986246449083372bdf20541d055ed871e0d42af5c8872b5d521e1b7817d04d6521aaf4c921102a56baa67c66f299d579e0c281e2abcb15eca7955e3879a17caaf0c8c50af64ac4a7955df8b8e57640d682faabbb09f4a5355db869608b2aecc7610ed6171aaebc0a70405575625c95d380f6039aae8c2730581573e35d86bf0b8d40ce13e9032ab9b218410155cb89c21c12ae4c30d073552861c194a0a7ff132c9ff55c787ea505a98fc7c3263d0b8e1fc82e28c53106c314557587fe55d2aacc5fd2ab1370e1ff8dc2a1ff177487f4f8588163e12886c05d221952061ff94808c67103c3194f8787f23e1aa5cc3832971448622b9120aaf31734abc55778bb655da894c059225154162c09504a9170d7ca4554a786de529a7f1c0431fc5449e0189126a13300e484c42e581ea0b92279c3b909e509ee0b2827a8fff05943ff4455876e1152367c25d0d9d56861b19524a8db0e04a36559b86e25682accc3672b3550d62be9598a25f00e489753e180ca50d29dbc41127c11f5e1b287d69ff3146c7fc535d80964eda156c07726b903c615680f0a9bb17b4ac0536f86da5372854c43f215101e603c936ea72301349c8543d87164c9ca1e87f88d9f0e5436781a5257157162b884c10b2554962bc9524ab8715e41cf92a12a4957062ba835f0a7a16449669518a94b0d9c2bd883d24ee052ca52928aa70f06849c3546d8b1251b2adfc58906fa1d2ca7195aeab7b115c26d84b2ab7715f427485a0ab730d5c1cd55858af25612adbc39301aa055aadac5870b2144868908490ab671614ad8c5750b2156be18b83a2ab5b0494a3a55ab8afa136c2d055a9a4ea1fac16b8878ab4f1644ad2d31d0fd93bae1c68eeaab470e5c3fc55a18e621f7aacfc6c1017156761a5833f02fa089aacdc57b02991d8e36687630fe9566622b84db0929565e0528cc2ab2b13140715593829a564642289210fa9563e27185a0ab1b01c49bb558b8d361f8aac4c6c70b8d561e26e9442ab0b02940a653ed8ec64fb2ac1c39701721fe435e93eca74f0e5c0ab448988fa12242b642e38bf600b42e782e3272614dca3f942685c700b49d342e185c60cd417040f181e24f8a314c5cf27c21e5c314489da5f62272ac0c04b07b555fe2f1934caafb00e42ee9426aaf701a498455798bf21e2c3175577853605e2abac0651b8555069679540aae713643a05571859e0672ab7c4830d394b1e2ee92c6aad7177401c956aaadb0bf496e52c780724b1a48dc065123555ae9dc829b214d55a601c85dd26854b1e1e392c72685559e34e80af0d3d559608181469fdb17a40238fecaa83173c1e3442188425502970d2e10fa9558e403940eaac300f4083555f8f2618baaa6c5ed2a9955769439342909321249a1555ba8c60f1aaacc5cb0c59555e2bd83670fa95556430888aa24b100489255538eca148aa9cc60907c910e62f48041087254e2aa8c3bd095d553e56f80ab1519553621a83d2a5cf4b9c34f554b8212013aa88c0492a2155260558a84aa8f16f435252c180b24b02aa2c05907c5550e32b935eaa8317a4a9c553f8cae1feaa9ec5f90f2218baa9dc5e9086a54e624183d6aa6f10fc48955358b6a1a92a99c859114a0f92a98c103187154be54680a516b5134e26983c6aa5b11c420983c691eb23d40cd552b877a12daa94c0a51265549e0f387c30406506442e927510ca1fc416b823caa4b02ac0a655238cfe1a2c2e3552187820ef4292493989c20f9c06a8938aa3f0de416d951d873e546e43b88888cbb1f3432e856caa3315d4a455517823a048c011487b8b0e1f0c2ba887aaa2b)))) (q (q (ReplayFast.packedGroup 6 0x5dae021804505895da60518b8caecf0dc4a604ead814602945b547f7872e1fdc9d3852109693a7674e8ead01ae036c7c957658b021f8c341968eacaf043cb2b5607ac0e0222bb1c64f2b955d8641e94f28fd71fac192815aa8d71c34959873691831d3ca35450b9182142abafc4f70ad95d76936974b86ae0e82ba3c65101115aee41b814094430e3cb5d4a1f943e2884011423b85ae08eab9fc2bf0bde0b0ab9ac38f05f55746ae88878ad8f01dc09456b98bde1cdaa9fc45709ba12cc35d9734834f0e3c0d354bd84fa57b2035c1db03c601ac977445988b20d42a02c0f3020d1fae3f5815a9aa7221c71f48f78032041a3f5d6c7297a2f8c3f583711aa61f7c3f086650ade1604b5c8b8b16d6131405288f717224c9ca9f8657280a03f43509719030a2104160882b04fa039c03d87fd03bd23de05288f6ad730d8c05181e72e8e59e6b2c8202ab530fa425754bd8fd60dc4ba9528387062194ad44e3f86fa0e823f5c15b1aa65b1c1b48be30fd64a0c5c797371af60d8c0f396b92cf209cc13e8cb306fe0c4471f8878a5072f8c94183691aa65d2c05181e72ebe09f4b5c5397832e0654a5e528397c60da46a996c725062e3cb9b836303ce5ae41399679272e5ade5c781e706fe21e43e196b6acf30d8c41d885d028e59e40fe56b986c60b04161816f01fa5cfa941cbe306d2354c3e083672e96028c0f395e51076210443081fd02de0b04139827d10f25d241379742846b0dfc93a8875046a21e23f5cbe306d2354cb6392832ec209f416082c302de03f43f58b8f2e6e0d8cbae47eb870a0d9c949883b108249d443087670fd6028c5c0c1e703f91fae5c58b9107061ac4b6087eb2d722e02bb0cbe325060da46a9974b1aaa5d7e0f380a306c61f04af2883b108221840fe890d02de32bcb30c2c106fe5982baec1e72e7f5cfc0a3567981fa59e2b5cc7432d715d6ea21848f2eb3011c9c7566b97f659ac5fb57578c961efa6a9cd5302b55d46948928aae9f193437e4d539aa65d3c3e3836907164ab451c971ca5070e241b497509aa75d3c1c4873106d25b1c5f18d5316ee079cba8975729e635446ab85530d620e0c94194b8aeaf079c41d88651aa25a4c6ab575588d244bab49c3830d6208fa6a9c38906d25b1c05d8b772ea6028c1b181e70f8e354cbaa94f31aa2051c6ab85530ab21ac407e83830fde249c42f886904e65a4abaac83b24ea35446ab94c72d82327cad68d46aea70e24ba8c26f07614e5e13e8cb28faf0d943eb93972bad5d3eba5871b2cba3552ba6c6190efd5d2eb638b76ae930dfc1c18cb4ae8f0d8cb0b571dae3a4c9aba2c61b0efd24b6934892cacbb5974af2574387160ec2ba0c64d0e0d5cfeb2c81fcad035a045a4573d81465bb2b33cbfb2cba599ab9dc38b2d155a662709698ae73179c2f086fcae6f028c5c7573589ba12cc35f85c72a4617b42474eaf81ba3abab99d4d12a2d53de457882b08f2038c22994f6ae6307b412e822691ff23fc37248f7898a0e0c35888f6ae3b1b1cb8e572fa4c6039ab47c7c72b4602e4309968eae5b0e1c1d8572b86de5ca61349727864a5b62b92d47b0761531e1bf94c6ae470e1c12f83b0adbf0dbc0c496deae43003c0108106ae3f1fec3fc86c72bf55c76366950aae370dbc39a86970fbd5c660528148ae2f0d9cac257158c96572ab89c74d23555c461b39292adb70fa425a56c7ad8e33741c496daae1f1a4c26e8702ae1b13d43af872b2c755c2e34096330b8d5c26369825aae0f035412d570587f23c6ab81c27d05f15b6eb6396db19b9581e0349606ad570d9cb555701898a11e2b7fc12b1bb95bf677d9059025642fab6dc3252db55bee09790beab270d9c2bd9592adf304bc76756a1ad423beab6dd6db02b55b8eb238156adb75b8cb6d4f4580e24bba756cead1e8a03747fe56438ac612da038c0712c853a767568e9d01b23bd2b7bc457096d5bd61f384aeade70d2c11256f1820e0afab4ed69d1f515bbe306877eaddb566493180deab131d8cac487faadd70e0c93c545186ce514494942a985520d42b74c87510755b9e8eb90e702623cbab53d6a72dcb01a409456e384d2056ab70c87705c15b7e01d8224adbb0bec3a187f0adb70dbc1d856b380d25acab6cc38907615b5e1f9862eadab078c0ed806b26ed5b4e0f181db206b01ac81a56d181aa11eab67c03d05891ab6087811102ae02ec356823f0b5207a440441a78242069ab66c5dd00724ffab65c7432d931aa43f556c78732056ab62c74d19295b0ea8b95b6abdf57bc49056c18b1252e2b5fc52d02895af613081ed25d30e4c97456bb8eda5ae609282fcad6f567c6bf4d1180f602040ee864f1a215ad629f8d52ad67019c0ab56b187225a2ab57c57708de1f52b56d3ab0a49577e13e966d252e1f2caef55c986f25722b55d29325165aa607e962a8ffb0e5c3fe56a784fe03bc15f56a586960b1ab51c35b0fa54ba636292e8ad433e7406b9000ad3f50b40a354c78e9a531a11ac2350fd5577e13e9297071a1f34aef569d81ae3c22b4dc17d04d608a2b4cc64b089d54fe16282c30bd60d14a9f86a0ad2f1ccc0c282c4ab0702e435c9582ad2b115c24b95f125f134a62628d28ad270afc1a8816f03ca07f2b13d6270a4934e610186650ce61f8c69c56918cbe0242b26d64d2b095a3e94e810cad1b50b4ac256458132) (q (ReplayFast.packedGroup 6 0xdb43f4838317ee040c0a3884110c2080c33286730fc62f5a3f4c3630fd235e219cc31f01460d8c1b683890fd60ce462e8c6317521ac43e181e7121a080ca0c885d10c609cc93a886524d208f4a7981930aa65b72486c6650ce61f8c61e433986da028c1b1833917fa35e40f387e98206051c42088611a710ce618f8be305231f0c05183630fd6079cab2836d1076210443c88610672080c0fe866505221f8c356c0b7061704247ab424d9dd60d2c9c341a7ad7620fa05fc0bf02b5065e123827082e30934b4840bf834e5cdc3f48d7b121a32cc05f826f0fd63184185827506be0e2408181471076210441f8875105621c414e816f02e22fec3618d7f0f861d341c082dd10f2064c0f282511a2258b20b8c7eb18c209d4b5b40bf921a32cc3f49737171e1fac630835f04ea040c6bd830b028e20fc438829d02e20a7c38f8723107621d443292751aee0e2405f966b04c6599a05fca6f14da079c1bf94c71afe02e4ad186a90e8608fc11e82df017e065c356490d863e1fa46bd97370fd6318408183151f524a3483347e9ae6e1fa4659832b0fd631844868bfb04c65f02486c7eb06fe2e3c0f38c6104ea0d7c1848103028e20ec43c8da9251a372a3f4d7370ece35fc3e1832b0fd631841af8b8f121a2fec0f383830fd235dc13781032a3a051c439c83b108221e443083388fd3079c3b38d7f0fd631841af83890d621fa441d95648fd30e0c3e1927510ca21e411e8273032628846b382fa834f21cc3f48b770146248c1c487eb121a599413783b1067e069c5fc8ba9062a5efa0d3c1a72bca2104430882b01460d943f581e72baa575c32786431afa30f461780812e7a039c05d84b902ae56b4a6987409afb079caf2884110c20d9405181fd0fd635f4ad187710e7245fc14b82951f364a3482b4d7d83ce5794420886101460d943f581032a3a0c5419c8d7d07065db2b32d5e5108a2484b3581e72ed24a8cbd854e784c6539a3f4c873124624343f44bed807e5262486c3892cc91fa64398b772bca2104430882b01461d9c1b2892307122434137864d07620cfc51095d517fa2fb42c495e5107649d4ac8965d0cca1c6c3f486feaccf3e74946905886730ce414681fcabab079c0fe95d5040524365bb95e510822184051966b03ce24346a8563faf8e5ef2a73c1a1278658fca73566584c60ec419f8341270e58fe0a88eea90e72ddc3f58c492c7e21cc491966706ca2edcb3281e701462104430890d040607f4657866502de193413796d30dfd599e13a963f10e6248cbd583092cd6193413796beac7f21ccb338bb71962079c18a97a32e9258fab33c87304ea0c24bd196672e92079cbb6c3650f82210caf2487390e62ddab40c87510f20794adb80d5021e09440c982da90e7248cb40838904c60ec41a092e92f6120e641c8872ad03248cbb697af06125a02bd7c38904c65f441d847e98f6e1aa43a187e8abab19940b787072baa078abb6c2631246028c3f597bead7f579441f8871106e0d9408197af053e05bc38d81e30f7e01ecb5f4b8d86120c5465849238fd60c14195831f12460d945c6976d1752303c0f380a32bca5ec441d884104de2184aeb8203187a1994bec959f18c55f6626e87c125061aa4381576d971a0c14195831f2eda5e8e49180a32bca2104430959f2cd6079c48697a2aedb0c14195831f1246599cba481e72c7f0d943e095e51076211443c892104ea4a8c65852e78bce4b9a5c6c263060a0cac18f963f12471fac5a48b3712462e32b1fd2df0fd658fcbd895910cee59d461e563fabca211449092a32eda58fabebccb51afa5f5613a87212fa7040c14f576dabca2114490883b06ca1f049518cb12eda09d443c81e525d15f461a092e8af9f4ba462e57cd84824f0a6b3c7431ace16243f857a38af65e8c6ba57cb8fd63122be4c5e504515f1e42289212545048609094d2accf2fe43909666af8b1c6c3dc57c38af62fe4bd1d7a325455f0618497bf820654767c7928d20912326a8e88c8af7b15eca4557b78206522c41d883f108a21e4438892103ca5edabddc379073d4abe1b3857b107a49dc95757b9907e211443889212f6f0a743ea816f0cca089abdad7172562533abd9c3670af620ec48a92afab324abc3ea57af86c25ebcaf257b18fd62cdcaf08c5caf5f040cbd6c83f10e20a72b96c2672e595eae0f383652bca0dfc3e08842af53178439c57a786b65d46ba8839aaf4b4b0c14f57a3923e49a4a4557a18036003405950039f463c0406b9002af3f0d5c0ff52eb87264baabcec5d102f15e3e06a95b7253a5dd4bc786a10cb212cc98b979b896e0f9c276579986ae080abcbc659096d5e560518f9caf270b0c02482c0af23004400380b4af1f56dc22b84b70ada147c98b578d803a003c058512f87e644bab5ad6b51a015e2e26280a701cd1fae3f5815aaf1313641f380d50e811b4e06a95b708ae1b4c98d977989665bdc26c9412a9471c6ca5147eb8fd6098cbbc56ad87ce5ab2bbcd77902b55e1e06a86c504a95de61929778aed335d4bb495e52cb22432bc2c88f0fdd5e0e0f994d0af0317ac711517da2fa440c0fd8f8eaeff17142d98736aefb17ac34f5779aef2056abbdc7590fe15de63f5977786d25cb2496c92d0fdd5dd636586d10b8d5dce090811b00455dc6160976f80924cd2bb6cd7d070232c2b0cc7cb2c31) (ReplayFast.packedGroup 6 0x7dc64a8caf014a040c262829d02de5cc433284772b6e42640878b2096930e04b404711ae621f7c0c0871093730dac1c381ed0f8e0d4412e89b3118e4a94388c7110e79120612e81ed0fd612044dc8c61187a0d9cb8b88451242533cbe749b989020e1c12e87c306be26e441d89b51a222e345a4838104ea5a024dcc35f2b0a2e2c69b49b586d60e1c12e89b289030dac12e81ed0fd6120463089b9136a5ecc93a8d1116ee303c112946d02fe314cadb80d52e652dde05680af136a26e46888c0f28da5b0c629448189022dda659c35f2ac912061b5825d03da12043708b8d169209d40818b371aa92d265a48cb0890312041c08d11193d12061b5883b24ea09743e1848125565cc405780ad02ce32cc64f946d14725b0c6a34cb386560e1c12e81a129ce5b2c95c4481908a248441d835f070e09743328d112cc632ccadb80d504ea0c2408784809a2309740f68cb581aa3baa631c35f2c2d2ff62c4977a94df0f9c2274a6786b2593237fc707094a1bfa531c361299d218e189942d29151c8e0b3816903b51c7e2528156817f02fc0ad433586420ec205fc0bf2f9507ae2708334817f02f41b5826917ee0e2405f89b3171a355c5f1826906d62ff4631832b06be0e240f5869129ae1f7c2b7871b0206522c41f8871053e09d464f41eb90c61fac08181eb0d621c7c82c91a717f64f2447d8f9d23560294b62471f8fd634d4052829117f641620f5c1030f860d7c5318a67195e35d469982750e9a5614052883b108220fc5378875105621c40f481eb05be0b7414f811104661c8c38f80df00fe4e5a631c36b2b1531760bf80af04512ff61c492d897f74ec4021937b02ad02fe05f97ca97ef02f45f6c36b17af09a43704ba9807602ca5c8c5ab0da92e3e14182fc9717040c9494b77af7a355259bc35f0af65ee494942358d62469a05fc0bd04d20dac370838907620c141958b3706be02fc5a4827516ee08d448a92a31aa92cde0818b36846b1f0c3a6823496ef5f0c5fd4b49ac7e32ca59bc35f1afe5f5c9619292817f0d7c43180bd06d635ec65887c10af609d4bdb40bd817a4b7c05f815a834b1a3c3ee40bf834a02fc05e8b7704c60e1c3f58b371692040c5c8835f0fd62cdc184838104ea1f0cadb80d5021e120441996672002035c09f4b7784c60db437042db9076210443a882b05b6595c07146c98d924fb2439c3bb077e5e34a8246c98b0221ca273c4e7066b193c383420383b62fb40f041a582b60d8c05f836d017a1fac10186c304ce5cb4b448305016e1b241b6972d04ce0e1c3e392ad01460d8cab2883f10e22ddc19a83052b6e4ba406a86c52f0e0d2ca9581a503821bfc382950d09c22e2c38d97d297171f842b085630e32504c25b4b77814636d41b683630146559441f88371076099c370972d060a56dc97486c52f0e043c0f281c110f21c1413a84e1190e040c590c081027d1b2661e8c63136e1b84a928c5f181e20ec3a688752b6e5884bc3448784c63e72101c0bf017a080c05b82632f29120643a887905b607940c9825084070db41c387c7255a5d941c3836d01460d8c3f585810fc21c6c1018c6304c61b841d88cb5060a09d408197a5028d080e1b687e30d2a16043f083870f8e4ab405187eb040626e413189b70dc2317c607874d1f3a46ac24384810e1a1b24971420381460d8c1019564921b098c12a420386da16043f087e30d2a19941c387c7255a028c1b1884110c2080c0f2890d06a126de1c3826313670cac1d8490d8e221f1cbc748738d2a21ae39787dc8fd316043f187e10d061a547fd46e1870a0c7c1d846ad8e3e1c8c2d4466d8c1e171a334c55329710ce62c0868f2b0d0c2e2c0868f08ae5d6a147d275297102f605e815a846f0a54147886b03f908061ae8872817b02f4acf82010fd62cdc1af80bf06da02f43e38389255a5d945b59585108220ac41d8b21016e3ab405c95a31716131407180e701764e9c9ba8103010204247a98da71eba08cc11b84a110f23d6c13a942a840302f4acf87eb017e0db405e87c707124ab4bb28ead061608043f5836d1d5a0c2c05b83af06710c2e62e8ba9121a30f41b182f5a98a5964a924201871202fc1b680bd0f8e4ab4bb28ead01721aa4ad187eb06ba0c2c5fb965317ae1ab44208673098a2edc415886110220804bc582030dc205bc03d81e50c420bd2185c0bf017a079c1ae838906da1f1c9569765016e3ab43f581030616051c33488412642218410186650fbe1cbc51c95888617040c18a830a8cd335d4b428d35108219ccae640bd817a2dda13cc70d2a0e1dfa05ec0bf06da02f4b4480b704f21fac62487eb01460ce6081829182123d5213cc3af017e0db4ba980bd814602fc3f5833910c60a4405e8bfd175102f643180a306c61fac0f38b8f06562ff44d989b718ba318c6078c5f0f861ac4a6387e9124e24ac3368669107a21a4433814704f209dc11f823d020202f49cb4bfd8206599a536ca6d19612e3e1b696d890c75d245db838117f90a4643183af052129be6578a6d820609d4491c843028d218e1b687eb18ba318c5d48c0f0d6224343f4c1e701460d8c101952710c6154c93494f28523028c1b187eb05222edc356c27506da0c240818147107e21c414f871b0fc21604356429183ce028c1b682910fd10ce605f80a30fd60ce44918c6307062ea2491c33706c6))) (q (ReplayFast.packedGroup 6 0x15d493357d5928212ec49e57d38782170c2dc877f0a455f46a5288ceaf9f011c48957c7af8e47f41fd9218af970fe478e57c7880e104c8f457c38ae22f4abe0c35b1c7d5efe2f586a4af734be424957b795f212ec57657b5882e553abd9d2ff07a64c8c2f682c4a1bf04c486f57b189765ebea848ac4af5b130c264853d19f54eee2f393bb0d495db6bb68ae8af57060c02582c499cf1d343ac8ce6a657161c1be932aaf4b0df4af757a38a663532b62c04d2d895e6e2b88a1aab870d8cae1579186e2542c3f255a78b0e569abc7c581091d592613f9648aa8f16bcaa3578b8d121a3c1ed5649869a0a04b245785a6ea148abbdc16702d2077a5b1c36306ce2d8abadc1672eb55db625d8af4aed3060c02755358b5654d2b07c36f2c1d59c6b3891cc96ab3354ad08b54aecb05f4352575b82d20762ba9c83d2b415d26908922b080e3c8aba3c5e907a55cde1a2833d058d5cce01e82c6adbb11c45ad5601855e58027bcc7c904fa3de2b69c5ed0e6d5b161b780470096584ab61c34b06820b1ab5fc5fd1f095aee1f885b709f55ade29e853b1a095a762c5815aad2f0d5c1ad8984ad2315ccb51568f8ae615c466b5631a55a58c41a85685a5220e8ab40cb010a722b82b35c5b70b561cdab33c563095d57be1ad95ef2d452d8e29d8b62accb49dca615663a33e3e540fd9108acb30de45dc56558ae615c4692565388d24b1ab28c4e1011159362b384b6ac5b3bbc77b813720a15736161870d2b99588685d8ef702564142b0bc8b30b29582e29996098a7a352aaeac53d0f3d3bbe8bd8eef02724122409c81307455736b9f9650ab170c4456055658022582aa93c5c30b721e0aa92d5a125425d2a447c37d111e49e2a62c5c30b621cf2147c28f29891b263b186c90d064c92630c39318c11b263f486c9287b0cf43fc42f5815619cc17a485da87a055a147c28f10b91af61b3883d24ee5664b3180990d79547e05e8afca9d3179ca74869ca577177c95d551b87161fe2a82c5ef0e71534e8e98fa901ba3c22a4cc45709b2123a80cd01720321e6c803546f863e0c9414453c3864606849e18eea832317ac0c854658c761ef2a1ecdc706a1506606b8fc4a70f0ca4b4b4d55a33635548c852e38a96468296cc6df23354b0e1cb876704b204a28ecd1d908e246ca95cc2ef0659371e1798dc6a5275a74803448186f2120282bc03b26d13fee94e96090ad93e6e25684a508913ab625093269b971a5c39787de9b8f03d46bfc715051135f62f3873e846f223ca364201a98e51bc3cf414f840208dc0a74d7b814a5cbcac24d79825a43b26bbd5070fc135d61b68335870a0cd26b3c239229d355e1aa829e9aab132ca154d3987265a025f1c28317c534d609295b69a670d541d04d1f86b61f52659c4f50ad932c63af84f50a4532be77b8ef908063bca64fd791280131c630c8c7098c712fc0734bfb8b5617ac0354bf7a9d21a925f1c323270d2edebcd84b2971b52640ef4b37807a11320ffc85f10d20a4c0ff4a6da6761cfa534c3732b152326189961f291521c6bdd951b05c1210e0bf8cae8dcb0dcc39487e08d5f0dcc1a8462386460bea240c30711910b6e2f6873c854306040ed42338d5e188c37240bf872e1f249568a6925a102f60ad80bd046602fc0f6825f25d508ce42180bf046602f2148c30905bd08ce3f58c4906d609a437087fd2b161fac631883f10e20a441198be285230d7c1b5838b04d20ec418286e11366568cac5869109021f7c0f7871b0e1a0a8439e816f0c8608a45d481dc84670dac134958b18c60e2c1d883050dc226cc64f837f04660b6c1484a698d0a5a3a16dc27506fe568c3a1883b108221d441582df021e4e9c05d8d1f014a5652148c27506be0dac1c5826907620c143e492ad2b46562c5348d330206561441d883f10ea21c4460829f1aca1c6c3b787df0d2e50f2119c27506fe0d7c3f58d352d0a35d405284c51082040c16d882b0522565459b823314d9210e05f80bd17ee210a35ec66504511ae61bf94648543040c1504481a64e1ae4ad186bd06d60e2c3e492ad04d20d4469c84810d1a2e3259bcbfb1b8d210e3f58c4906d609a464a8b37108635525c6d5a30e2a50f2421c7c10af61f241b5838b171a2edc0f2963f06be2fe4658948b06fe09d44214bb78af608941a8816f04e60d7c08197ad29152cde04c8cb3107e211443889211aaa02643e08bb7166e07949518a6c966f0e2c1b587c9171a040c59b4bb7971a0d7c5fc97d5176d29b61af8cb106fe29b269cd2ad06a2089c24087150302171a69bc3672f6932be0578224966f0d441398b36992b0e2c4d94c61af765a044424c538e2e13dc14440bf817e355a61ec28505f5303e1be978497fb10b40444b8b89f21c625bbc38117fa1d6408b9370937309d44dc4b499df63e7406e919a819303243de4b21ae8e07624dcc3072a3d02fe05f815a90db1cfc3db47118f960a1c1a844818b86008414444778032002c05940bf8fd631243f580bd017e12041b5838703da1f1c1a88d11137209cc12e89b306be2e3423b96852aca59543a680990702040ca4582250aa605bc3f6886d053911de3f580bd017e12041b5838703da1f1c1a887111a2226e4139825d136611da388c25d06d60e1c4d986910e2111de41d836b171a0d7c1c3825d0f862d2441f8871106e21044588b8d06be) (q (ReplayFast.packedGroup 6 0x4ad470f934d9b4639841fd8e509c3f1f2470f82d105b2378a95acd8d1c0e0fec7024e77877a0d341a482f907e6384c70a8569077a14ac3e48e9105a2387e4f489d30e962782709ce031bc638bc4718e3c9c030ef41a6834905f2380450686511c2636446f181331c65384e2b483bd0a56387c6ef8e071c16384c28182d313a5387e1de8e010ad214ac70f8df51bd64fec6f34e1f8f920b3c4f489d313c21d2c6d181331ced28362b483bd0a560d341a482f90f92271c5068a150eb238f470982cf1be938067008d991cae0fec7234e019c02364c2028e429c030fdc2088d949b731f343e587c90c1a1e1c3bf85c70f4e54821e2c1c7078a38046dc92b5269a1864c278e1f081e38629a6d2b51c36100c70f52b587e64f9497c8e1b07f238626dcd2b51c020f141f985691b7214ac9a692f9306a0fcc8a0534d87e64be49a658578be24d72c2ace4130a71e4c74858518942391295ad2b5078960d6c1a83ff0816390ac1ace5507f23912a10c3f325f14d369a683f90806391a9a6ce57081e390a95ac3f3007e4d02700c1cf038e38826dcc06d078a0fcc84f43c5838e073c71098530396071c0da928506920d347008e170bfa1e546f0942111ce4b3c1e282fb1c520b449b293dd00ba386c6dc934d0862146495a534d9c2e38a43c98e1f306a38642f8934cb06b000401f94372772372471382bd26f50f169428e172842239c96787951bc24d143e6856b0aca059c4268e1b077a1864a098c71309e10b42f585ef1c32387471183c51c4d50863ca8de10bfa1f240b3985111e238a471394211c3e4f943d1851b1c3660d43c058538396071c0da81cf0f8e059c4728e211c02385c2fe88f11c4e17bcc288e292842387c3d192d6a84317f44788e270f9a50843cd8e190c624f144798e230c2610e471286dd1c3961462fe88f11c4e1e4c318862f278a173c7118e19309e4ed421c8e1f1c3a4fec36e8e1b0c2a3892c27c7cd0f96059c1dd85f10b8d0f162e98469078961362fd85fd1c0d396672c8e4907f6366aaadc4690baa556c26b584b86da1f822ccc59925516126193972cb08f130433792e0b08b6114586867715e56116339867115ed610e2e783f927256106305861703b960fe2fe862eaac7018c28483e485330a64ab1583d8db619540fd867ab0770e84199823eb0731ac498f583386ca19c4970582d86d64abaa60c3710afe5302a9bc30f2f75401e80395371e4160763d3881930666074c1683f33072401c78c91ef282604c486a5839826a04ec86a944520e160b63d38819306660741f9841107ee60e4a098f2103aa60b2c1cc7a7103260ccc0e8411026a3b8cc1bc1d5217d60761f99201303a07548d05833b066075402083f310321e9c8d08135268242fac19c7a70c8e20641f99832b06b0b2c9ee583387b260c6c188f2f02763b3ac18c13d026e421a40fc81f242e47bc204921eb05f0a5414b9094b05b46848c883f7231154de8f78411243d426609a8ee2a00f401c79783fb2401401e1fb84051e31207e40f920107ea48c240fc3dd07fa60b240cc7a90f4e475c40c983107e610148e394132131206640f87a90c8e206478480412a6d20663d387a923ae426440f87a91032471c212941290331ea4803881922b5401e3d481bd22fd206640f87a9103201640a8900722fe60bc8e980db3066072489158338056020ac17c43726fa3ea240fc7a9103e45fa949c13920cd426609990ce903f1ea48dc87a723ae1e848f1982f1e124edc44d880b103e00b4c1985d9039206f489190992a3205e48ad81f720ce0a2c02b80830266433c9468151252560be3d4982e8e4f182439358338f5246e43d391d7082260c6784982f83aa45fac16d1fb07ee485ac15c039225960a69a283e4b04f44cc8e798258536417aa71c37d0b12538cbe0581db03a3cbac11c83d2e21608677883f71de533e667c8ae709762bca67cc4c9098633e2ad2c5872b49607e26384cd15bd5c961b59724b03b0fec098921f2826439ac0dc36d0fbd606629e8594ac270dbc0be9612abfb0dbc1a595fcb02f0d6c33894b32e95605639897ecb0271b8c40888d2b0230db4b4457db8b0a14c42c857838706569aa73c31f29cd5c662bc9718ac6b0e4cb1a42e380b20b8aabbc3592fb5372e1b98dcaaa3300d4abb4b8b86be5462067c0cf2f050a1e1438b8ab01f00ac899485380ca214a43ec35b10f94eb631d93aca5c315cc970580d8a7633125d6c381175950b61ac942ca957161ca558590b0171464bfb580986fa0dec1bc8bbcb00f3c3c2058f2cb00b0d8c0a657db86c65f6ac01c6190f0d6006ad08b40a85b50b40a652b1a562530abffc83d2b3202641b7822b06965292939d4a52b320d2c93957fd80f212d2bfdd71717395fe62b584b2afef01dc1f857f58022001c05857f38c3a171a5b2c53b16c95fc629e853b1a31461e29d8ae09df33be48c38407082646028c3d18707f6463a0c5c73303155b16b6283d48317062c2f9570b8b8e07c4b8557cbaf8e3c3cbe58f2c9df33be477883f91de55fbe2d583f0afdb0dc43f255a5ab4a164aa55d4ab11995fae9fe84b6afd3006c05857e78b0e0df499657e58b2a155c1d157e3889a0eec1e685c6afc3244422657df86fa4c7abeec56b095d5f6e1b38b56af6302040a1576dafb65db4bd897b6afb72ba4576950915855f6620991f0afaf) (ReplayFast.packedGroup 6 0x7842d2984f0f8e172c2e68db31d06085424695348b4b390430f875b009a238c20385a5307d27662f887cb0f8e1cfc15e8925827a04dc6e9404d9c2a1d6c30f984f0be2390412987cb0f8e2494309804d09171e8c39b404db09e17d4026840713b204dc6ec404d880e613c2fa85f1009a03bc1ed92f9086a122c7348e6b123617343cc8dbb00de214a245c407091623944788e870dba4494aac8db3091a3a0a492c61f0eb639044928e9093b316944784925880e4f523adc3c51b49187ec2785f50be20eec1e2862103c239043e6856b069215943e4834d02ce1d6c6c68d9502c231c430a82fb1b46367c3c982d11bd6187c6cc892513be362c65d89d91b3a172c32a8a0d11ce236c3a883ed1951277e1e2826b2a2204ec6c449259b4618843e48da10f7617343848cb713be32fc315826511ce2ee435988da8eb7398c72083c50c4207843ad85f107761f342b583490aca0d340b38c7105f6187cc2a87bd1c2a3a4402b82d12536020456648e3827a382a42cc13d1cad1d6ec2786d71b161d6c7038e5b00ae172c36c8e5d0c263984a1089248eb7613c2f883bb0f9a15ac2b2816718e218543ad8e890db249623add84f0c2a0f0c3ad8e811c1e172c02b89250836238cc2b81371bad1d6e36c813d1ce2615c09b8dd48c3f108c97c4027804e03740414253878a1f2c1a487c9069a0be412981c90c3e36447018e351bc617f43ad8e3d15c62ebc71688591b7238bc30c81330f0e145c71948598b9e1f2c3e4945f0c5e1b5c3c48d8b11f6216471b4db98bfa015c47286b7a50a4d1435b93dc975f0f146c881c91c6a2b8c02b87cd0ad615940b383bb0be231c47179417309e184c71c8167077615943e6856b0be231c4717804d078a36440e48e3515c617f43e587c71b7238ec5d7817d042e541471b8789278936e62fe85cd11fa55d43168e331c621b64a9d8e36975f4e441a187c7069a54440998e330f465732571c413080e38b47178619309d1d6e1e2861f1b22380c6f18253039238d49d7928511ca1d6c57183f308264be47164ae3aaf238eca88812b1b991d6e12981c90c3e38d47018de3275e4a1447285fd078a364410b875b1c6e1064571475b84a6072430f8e351c06378c9d78855259e0f146c88217042a38dc6d5875b1c5a50842e58e031bc64ebc94288e50e8617f4709862d175e216636c8e388eb7009c2e5952c8c3f094c0e4861f0eb637b4129861f0eb636e442c8de11b161e4c2fc875b27ce4a144728a0d1bdd37863c9875b0dae378431883f308264be47294de191ca4a149f388589b73187c129875b1c2a37846dc8057253610640988df10de637a26f0cdb91b1637842e58def826237ba6f0c7930bf218ac47292851bea10649f38de11c1d37d642c8057124936e66dc88589bc3104c2038baf1c0d36e636b8d8b0f2617e402b9365250a23940988df11bde4f1436f8413080e2ebc6f34d8b8f9a1f1c6f04baf8c2a613cc2848e39cae391c7398615309d1d6e0e483c51b3636346c587930eb62ebc6f58d9f0c2a36546dc88e2975f4ebc94288e500c21e4c2fe83c5253618ac1f985cf175d37ae3e687c70dae1b646ce8de1842e5df23add3af250a23942fe83c50f9a1f2c0b3984f1b26173c0cf98430c56102c6ca8d97077a171c2f58d9d0db212846cf461f84a607241a6834905f20f143e587c90c3e1d6c6cd8d8d1b16368c2fe87950c324a14c2787870efe23946c985170f124cdc6cc475b90b2378430c875a9bc3015c1de87cd0f961f240b3984f0b8e17242f78de11bda37d43c385171bd537d66fa8e8d0f3255c26f5c5fd00ae1f2c3e485690a4e1dfc3c495710c5e37946f98deb1c02239a6f6c1311bd9380696793b69bc31f2c3e48de11cfa39243c384110a2e39ba6f0c7cb0f92106c2098e511c8e377e28b87868c3f094c0e4834d06920be41e2861f309e377c72c8de1080e104c7214de1878a36e46ca4ddf9da61f2c3e48ddf1bc2366c6c68da31b260b3c3bf85cf0f1206726f0c1311bbf1f2c3e48ded1bea379c6f2984d0f0e1dfc27e878907c64ef4c21461f878a187c6c688598262377a30fc3c50c3e184c6d1875b826237d230fc3c51da6094c0e4834d06920be430f875b059e37da3adc5f503920f14a118859114a1d6c27e8de11bce04c46ca4de1878a0f8c1f98db9080e4be472c4db987e60f146cd83f9175f4be46c9475b8bea508c94288e50b5607241e287cd0f8e1f243c087891cc637dc3ad825d04ca1a7c0988d9b1b3e3674506c5cb0db218aa3adc7c90f021e242fa9423250a23940e483c51bee1d6c36b8baf0262366cc21840307fe18ac6c98a0d1b2e172c026953b1b392ebe1e286310262366a3adc75b07e652323adcbaf0eb604c46cf475b8f9236e43ad8c8e9b731ac43ad8c88975f1d6c5d74a0d9cde101c6cc475b9cfe101c6d24253869a0d2417c83c50ad2059c0f085e51b721d6c2fa863b0c6e182c307852b1d223b4c1a4834d05f2385c70d834f0692094c3e48de11bbe383c1698509141a32b43588ca89bc34d9442c88a52ac63782506cbb9176a1d2c5de49d39ca60fec6d2475b82ce0d341a482f9078a07842f28db90f9a1f2c2b4984f0b8e0ef42958e011c3e1eb43288a0d256a4d3473189d307f637947168e4f0a121d6a4e9cd911b160b4428489d29c3f15a41de852b069a0d2417c8e77141a))))) (q (q (q (ReplayFast.packedGroup 6 0x161c52a8a1b28621b046e6ca3f099a251a6d0cdc11b4137161be839e9b83003c00e84b914ca02cc1dd8947143602946cf8fb29b43368451c4d8f87760ef4328844894cb15f46c7494f8b7e16e42d885c3129e34dc5324dbdab32555c04c86650926286a6ddd521077a0494be94a5b8a7a14cc52d4db98a4636e429e8a469b731d9452a4db386ce368e41e92772d5e56626d0c4b907760ef42248947099a193c51f4d9f88d611a4ac94d9d8d8212ba6ccc71b01fa597a6cac7c92539363e1df83bb2a1e124433280992b2536361dd8d8b9ca64a726c4c03b2c4932fe20c85cf005a0f1c9ab8ae2996f195c32d8256975f16ac2da86a091ef23dc0584b9191ee4fba571c05301b61064041484980b200ac42449e98ba218b24f0c3650ce215cc3ea492584be60b244ac3f5112a5d5244bc65717221a7242cc039284d21462bf984a905b1da4291475b8a0a37da33cc367105a555a314c4c31a75187e2508e8a8be34ee495f861e8bdf035425845a780be507a247c5fb22510f163e587c90c360bb43bf42e39cfe1e2c74742998caa1b6433d41b78a324502063c7cb0f9218646ef404d869e0d241a683c5009a06dc0d881b3018e0fcc4f0861d00f2613c171848f1b3610342088e65053239ba247c3f300f218741a78349069a104c207840b1b320a646cb42e387e601e430e834f06920d346c98e490832106c7228e4705334bc4c0585172ad9031e171889702ce01342d18185030e17bc2f5861d091e0a643ad81b3036206dc7108e171c4e388c70e85f10b4e10a406345f18db2128471245a78f3218c447392cf291e04c40848dc0818f00b42d38e3b1c661e5c06393b88b4f4dec492448f891e0a643ad82e3009a06cc7218e451c5a1874098813d1bca10a4723448f85321d6c171804d0366059c2f885a31c5e3954997885885331d6c02682e302ce0a642f785a3036638bc0988de7026e21446e842998eb601340d981b1036e059c24785a713c218742d1984f0b92061c0c282991c421b7c31688e7259e19e471681311bc90a669bd862913d20a6471a8e2d1b9a1b7ca3042999c4238647148e271b921e4c38482988c534dec4928e351c5a38ec71986df0c5127861718897809a06c470d4679805a3dfa2d3c04d03625e04171804d0362059c70d85a38f9a1f2c1de97f2891f01340db81b103660b8c3ad85f5309e0f140b3848f05c601340d887cd0ad615940b385a30bf2386c7148e23077a17ac63845a3809a06c40db8e20891f123c36f8e20891f15ac25c85650cca123c2fa87cd0f96169c23485a32bce171c1de844d1409169e7168e491c8617e472881311bca148457145a38ad612e42b28665091e168c2d3802d08d20f1c44b92cf11de239c33c8e210bf218c43c48baf1cbe38ec74689e10f36145c73a4baf8e4230e2171c04d03620f141718d8e93d3146c57142e3809a06c40db8e21009a06c43e687cb0bf6101c17183bb0be2613c9af861b13d2122cc2993c50c621b5c5d787cd0f8e388cab78e1c975f1b7471249e9809a06cc0d88e1685c701340d981b11c2e27a402c804d175e0b8c65b8e75026237cc7c387890f263a3428d89e0996f013465b82bd05c6016409b81311ba637047fc8ddb0f263e1a65bc5ef0f961f1c39f4baf93d2393c09b81311b9e21446f24ae38f961f2430d82f70f0d27a602681b3080e17ec02c93bf13d127863e587c913c127a62fd88f11c81278630d877c938f1f2c3e487ab138d277e3e587c92e9927661fc948e938f186428b877c8c3f1e5c99b404d809a071471542538f961f243be877f09fa0b2c336404d809a39fc72083c506860d241a681c904a618ec306863d05f6187c1d88917922e238e645830d1991187e0b385e5042a4be44e98e6284a7059c2f282150392187c72082530f9a1f2cc2785c71c360d241a68e5307f6238c17d8e2913b219444e382d11c2927661a6834905f61f2470a82d113d227843a5866c91c7394c1fd88e30ca2282a471ce5307f61f2c3e4877d0efe13f428d82cb11c619b69e587268c3f01341e28d9b0392363a10ac7cd0f960ef4336404d8eb601341e2862103c2277c10a80591f0e101c2fd848b0c3e18c2245c40700b2505a10ac9df009a0f1431081e11c82094c0b382151c0a390c02b85fd09164f9c94288e513b2106472284a11c9a283472586f91b1527662fe929b0c3f4f1436b8d8b1c95122e72187cb0f92394430f85210c32504c2e4878707e60b2c0ce421593be0f1431081e10b9e104c10a92cf11ce18c4317983f0dae17dcc268d8b1c1e383425086df1c1108561298e4113be0854245841315c627645d78e11291e37125d7c4130b9e1f2c3e48057033a0b2c09b89251ba2146cc014ae3aede094a245c4130b9e0d241a687430bf20bec31788e711ca4b3c94293e71c0e384403b93b7291e382c6e285192611085620985cf0f961f1c2f7848b0bf218bc472928527ce1cfc15e8214891717bc3e6856b0f9615943e3816709160ef463889d9057a1cfa245c7cb0f8e398409e848b1cad277e72087cb0f8e1e243cc96b91d1d276609b8dda8c3f1f342b585651ca2390c2d2c3bd18e1085609b8dc4809b39043ad804d13b208543cd87991ce90856720861f0eb601344ec8253124a03bc47182150b4a173409e8e748b4b101cc1f88eb027a2074429937d00de36f210ac3c50c42) (q (ReplayFast.packedGroup 6 0x38146f1c5812539373e49e86a909b212e42968a390b2a233c41e88cd24ea29542c387ef065e373a6e9c6a914721f1c7058e0509b23862509d4fd2b4124f66e9893d1bc614bc73984d9142539ce6e98e118b0238426e9c93d097225ac51c86a92f36374c7388593119a233c93a883d1b9e0cbc3f78a549ce325ac51c858714a93866297979b0972296c5168587263e164c197895b1beb57cc4674dd39bea374c50d4df592d628e44c38a469ba725ac51c853d1ba50bd61b182f49ba7003c00e80b31ba63f32541c0a51f29296e2978a82946b01341a7834304be089a49ec3bd07820efc25881510a4a37d44b58a390776296c51a844b127a48c251ac96b077a005c00783bb011211240e181d503ae056c2dc85bf0bde1b546fa8a349b1714bc6c54df592d628e42df85b9130e1b542f7c3bd077e17ba51ac3bd077e0f041c595a309620ec40a8833f0a4a0be4a934a0f84be37d24e7ce19141d261eacf8021002e0e5c6ca969d0ece4c9c12c92c3130e160438f801d001e02cc51f8e19146a39c408b89ce9ce33dbc6e98a1a930f567c1cb8d950ade5a7401080172586055c05d852f12b6362c9338539130d39be09b90249c33130470c4e5786b6533a728c5751cad289e1b48e50941f289c2618952933f14bc4cf493d927a254c2648a0e927b1334263893c99f333e4260981e9cd7101c7864e698f4e568a722c3f31c893996ba988ce9cc353147234e5f94d221ca72ec3992d3929f62978a7c9cb70e5c12c4e598c9e022272bc58f1cab4b345c54e51864e0ec2727c103028139361d383509c8f0dcc34887de9c8b15446f14e43828a20dc444839e9c7b1d0c88d4e3b86323fca716c3691c5938e63988e3786e20b0a71ad59d294d38ce950814a9c5b09f418c82c29c530d6cae44e2784fa0c64712c38505f1388e32587069c430ca40be82c49c3f568470dd2cd0b29386626689409c2f0e0ca554a4f8a5e293a707c37d2b4d382e1f983bd1cc60eec00b800f0112274a703c10b1bb93806261859281c3043c0958157017603826dcd31d0b193636362931f0706264a4b5c96b1b7236324b5ce011b1a382c6f1800f077e0f0400e8e070df61bd4274893d140a15b43e38343069e0134509822712d602d433b80a71b61381e2d08e019bc6381a6c6ce0b0b7e16c41de800f077e170c1dd801d1b1a137c22584b1017656ac2d0856f0afe1a7405997210ca207540eb81cf0e6e08a47008a7512b628b44c384c524cd38061628e009b1b378cad58e0f0b3a385c3e38d8c9c2f281450785bf0b620efc1e08a130d3a19bc742856c9c1f378c49e8a0f2b56281426285bf0b62003c00e85a10afe284c34e80b31c1d384e2bf8e118f8e4a72707c66f014a3f02706c25f2589382e1de83bb1c12137c2244e099bc6282a703c57f1c0b14bc5094e019c02450c8ef982f135d380e39f87be9c033804513867712fd3806337867112e137d61c393509be715fc2d04df18a123dc26f1c00f07e6005c0448de29bdf0fe48c24dedac2e247a6f5d18507f646326f4d7c7080a106c20891ea9bcf0fdc2018f109bc70eec1de90069bc3103c78f4d8d877e0f046c64d8b94ea13344ad494b8afa543a297c94b0a5e207e6c583bd077e0f0440f8da10b360fd4731856c903f207c6c583bd1cf20fdc731481f877a0efc1dd83c1103e36362ce856c9b170ef41dd8d8d0972207c1dd859b1b15255e943912c8a5f252c1de83bb0a5e255c296881e92af252c1de8de312ae10341fa8de11e41255e6f1852f12ae28e26f2c3fb1e55269e209970492af0eec2ca88cf107a49dc4ab97112b324a2caab802f0132176433284930796226c405817722665ef44d3817d12e257944a04de38a5e0eec8fd83bd077647bc4a583f3077610046eb8f189bc30fcc6eb4ddf87ea3c826edc40d080247ba297c52f147137661b7817d2d4a4a7a64ac27d06de52ea4a7d2b12b4114be25c852f119e20f493b97112b324a2caab80fd01321c6c33289472bca25dcb098b8b135d14e61b58269192914be4a5857b0b2a164c29685390a5e161c5238a35129e29526ebc017001e02226e8c8cf0b29058e0b1816510d1370606a952a9b77098487c4a6586d26122239c57b08e6555a4a5c94b14ca28e26d0c59f0b3639b494e4a65801e00745058a650166368450d89471b7602942758fc49b77251c69b8a3e9b730ef41dd84eb1b3b193c2244d8f86d2295e13e83192949253e1de83c12aa50a4613a8290929736842bd894b0b2a164c2c285870a5a0ef41e08db91469252e4a58a1b14160eec467883d24ee5664aab80990cca57da4a5c94f1296233c4abc83d24ee5664238955692973684505857b0b2a164c29685850b0e252c52b8957077a0efc2708d9c94af36ec530495794ae34dc29e895694af14f4539494b8b0e16141de83c11b1e13844a585230eca29e469b895e9297295c69b894a929f36846e08a0b09c2363426c894f143615ec6e889532e2e0294420883d1162233c23a8a1f8ab6164a4a7c021002e003c00e894f143d3756052945a9ba702944a34dc19b4237026e8c3670af6611ca67866f0ab611ca6e7c9472b0a286a6c6cdc10b3a36326e0c3bb23f536f607e971094cb13945324da1941636846e08a389b43368426189469b4336842bd8dbd119e373a6dec4b9077620f493b8dbc9b9f14b425c83bd0b22) (ReplayFast.packedGroup 6 0x125c0fd96dc928f07ec5ad4941a9be527461a4935899a4cb22e1d3d7226514be29785c31f7a11a47d745c388de11c48f8452fa45a3f2423591fe87830d64a9b40218e965252007c00f004228e21dfc4cd2fc90ef618b85752b6a155c00b400f8b16003c0ad401d899a165200bc3591b89003e00e8017001e4c9c4af400f804228e400b83bf128215c41de800f12a6170c00e85870b26233493a94b92da224d21dfc0170a5e38444ad4017803a4c9c00b83bd801e00846e68a38802f295400b85c3077e0f045348a7d12ee0ef21e0c00f0b8614bc5348a74877f0efc0078a3e877f27941df86b113350efe4f2802114725e6c98f83830782265a1dec021147213342ba8a5b136a267a00bc021147225c400b801d077a0efc25b80d5128e15d452d899f0a7a5e0a4a3c7c7253a15bc29e8a552f06266a2dcc38513dd005e0108a3913ca005c007801d0e861fd41c487890a7a26342dc89470f8e4a742c0899b139e165446692751296282c52a45b986324c4200bc5c306d616e400b8bd725dd26360108a39137a1334c0c88cd24ea28144c689c31417161ca5c4a058a7a373a4dec0211472003c53c89bd13eb161cae049e58b860074b6849db899a26d61c1983890e740046b391a6801f005c2dc85c306d621cc136833512ee4bbc00e800f06561934382965103c125de4da85c290e7008443989771c8a38124c5c5871c0125de00e83bd077e138425749639b72519a4a3ca7d0aea296c29e950913c921ce2e1826d001e1a44c08981b1cc20dac9b682b52db1203613786e08b87293c4a3836d1462008451c8a4f128e6044bcd85c30972258c43989770b26233c41e94f3101925de0108a390b8612e4527894730225e6c4b188730b1e233c41e94f312ed258e51c85871c8a276a4a3c947004228e42ba85c3097227d4467883d29e60074993898b12c600746e049f5804228e42e184b9003a164c2ca852d264e39c24f7c319223524ce339919e90e724cc4398a131281276eacf8e0893075d84467497f8c961ef24b8c01d264d25ae1b689b292c7161c2c988cd119e49d441e950312fe52e44b1494b94f229cca3389da921b02eca7d481f83422432406c53d13051bce0fd91948bdf0e1c96445c3877a00741df84ae8b7f20343ea45b1869e378a1ddc3ff08323c2a010c01d0b62554200ec021147200742be85ef09d2252c34983bb077e5e34248401d903e00742978a2c8b63167c4b5401d903e1bcc0108a3912d617bc2df85b1001e00742cd80b312e21a9494e85c3015654a22e1c3bb0b8636c42348dac92e309b44b846f38de627bc2bd881f145927be2bc86f38de627d24b8d29d127b0d0c1a7804d044924be223854c90cf11ac7e746f38de6219c40f8a5a90cf1b042f7481f8042384c51c46f3804228e443386f30a5e384c4ad46f3804224bc40f8a2b125614bc379481f804228e44b58547103e2812497c4bf014a24ac5058a3912d6151c523492b86fa0c5ca164867804228e46d0896a8de7008451c85ef014a28b4051949b12e1170e4b5859f12d636bc73943c18b0e4c7c2c9832f1be900860108a1b078215c449589ee878324bc010cd9510ce0f0450d86a92f364c7c0108383133d00861c485ef0b7e00842e1801d0f8e0db437986ed0d225b640fa946f06a11bce1b687c70de6286c2f7800f303624f4136936d2db21c1c15a87af1cc124f637985ef0b7e00740fa8351127a5b6438382a70f5e531249ec26f0bdd24be43383c10b0e24f42c9492b90ce0f0450d86a92f365f7a433c6a90782219c2f78a1b12821b1449a83830ae21bcca558a61077a0eec2968d9c90cf0f042c386f3143617bc35483bd077e130c362899707061fbc495892f10ce205425880bb142a60ec4f74a158d520f042c384c3143617bc362899707061fbc493883d14c21bcc1de800f07760074bcd80b30a5e540c50a94ab12e20db4296826d0d2208a4225838903960ec2530d7d5098613245024a3184de0cacb6c4a1592b6130c51649afa3f6379490b43c18bde567c50d8a310782130c4af43c18de6466c1e085ef2b3e286c51885710b26233c41e826b1b190f062f7959f143628c437983bd077e0eec1e0858514c212c405d895f098647ec8cd81510dda149491c852d08e253ea379c5ef2b3e0ef41dd86ef0de626bc2708d8b1429363651895a1131524f62f786a9119a49d449e49af935e286c2f7979b09721aa4bef8d8c935f26bc2f786f306d25c9a70dc3691c7538262708a149baf0e0498f49af935e17bc25c84e11c1214b46e7ce1b1715365636285ee9b17375c77c4a1b8bde397c52749939e3239d4790493d8fde0df41c186c5132517be2f78a1b127a16046ca493d9b9e28e46c5893c9437373c51c89cf1279261e4c38a1b24a61e3c8ee4a1b8f161e648f24987a3c649743c99250927b261c2f7893d0a5a373c51c8d95143616045274a1b8b2a233c41e89772b42286a73ac3f91e6d39ce2cd929c930f24f46d0898702b538661bd83a0930f17bc1c5893d1472261c3fc854b0a361c7c134919a9b9f17bc49e859b1b2917be2df85b90daa373c2f74e0bb02616526f1c04d044d374e8fd921707f248da0a4c0fd013205226e7c93d0b3e24f46e98dcf07e613b46f18a39097214b43548595119a49d452d85870fde0ddc1c0871f0a9204944f2c52f13c9373e6e98dcf09da))) (q (ReplayFast.packedGroup 6 0x36da063c3491cf201c474880511ca610e424b8da5033e031c73f8491036e37da248c4910bf201346ff85dd007201542cf8083025637742a887890c5e239c96792fb078e55a40bc80a703ee0a2c9468db6892317e40268dff0bba00e43e3881b103a4bec47581792af218bc1458e8f0f121a9a0cfce2b1cda125c6d28439092236dc24b8da5087201346ff8e530bba00e40388e9100a206e40e98e151cfe181c0cf8461197e44146df86dd095a3a2a0cfc0711d2201440dc8e150c0e074c73f84391ca60d2473c87cd0f8e1e3c2348e85043a54d4352980b0bce37dc171819e8f1f01346ff85dd00721f1c9638cfd220a07dc36b86710d463a12248ce6d1ca615ac2b2809901ba11ac2488ade892f125c02844399ca6014421c8e7f082618ce6d2849783a238aa21cce53069239e402884391b4a103489b8e6c8873075c028434980e23a441a4834d0ad214b421c8e53092e37dc293850700f2385418182d9190a103c2088e7f2872369224bc0711d2210e424b8245848a39fa24bc04d1bfe394c01c80510f961f1c2fc8791081e17c4a1b93371d1e377447382b701de22740218d7d092d10e629680711d2201346ff8569048a39fc2e884392a7a239494286331bee149c9d780791c2918ce0388245087218cc3c78da491c306e4715478f809a37fc7488e7f0ba254f447392fb005605e414581391bba012c9bd463380ee502a21cc0711d22091473f87910bf2014420d84151b4a39b4250843909463a2c7428dbf141a06fc4728e15250a08e402e819a848b0144063c1d31c5501c602889c7282637dc0388e7f1cf201440eb81331b4901c6a098df700a2271c73c80711b4a06fc70a85fd00c2031c20a840f1cda394c250843909463a2c7428dbf0caa1b6411c88f4818f504c6fb805100e236940df8e1500c201346ff806d0ba2031cc1f819d11ce0b2c97d89df0f4a3a3ca8c8952818f0144a098df7138e39e43e387890f2e3a3c09794971bb901c6a098df700a2271c0998e7880a339044708da500e2031c3c78e7f00a209147319413133d09160268dff0ba200ac2039393027a239c73c92fb0c6501460268dff0f1e39fc2e88071018e014472088e11b4a3a442fc895f048a398c2039393026204dc4728df71bba4d1407794472a89257e3c7804d11c2077a122c78f1d2209143de80710c3a4b74c0595b6848b1e3c73f8071018e23846d28e41009a37fc4af89771cc626340b489710b464b7473c85e703c60914132841b1d0a3a2c36c8d14931b01340ef49778ba200ac203939319160c2487d497182d2257c3c78e7f00e2031c4708da51c8218742d1980b0bda37dc72982d30826322a4afc78f1cfe01c40638e41009a37fc4708da506860d3474782c1052e30cc609840708360b4c0ef8e631cf2257c6fb478f9c8223846d2878f027a39e23c7c0710f1e3a443d389768f1f003c720804d1bfe23846d2802b0f9a0d342b4878f0f5a3a3c8968847250a4f9c70a816927591e3e0078e41132e01c406388e1009a1f343e58343069a26341608c33182626fc16882d31c2a37dc308980b0b8e398c2f189d2818f39043c480c712ee3a443c7898d1d1d031e3c48e410f8e1f2473f879930aa51ac747407180e2031c731861d11c236947208131027a37dcc058e78818f01c40638e7f037a38aa063ce4111c23694063899e8c6725c40bc40c7809a37fc2e888e11b4a101c0388e4100560bdcc2a9393026e239c6ee92fb205e05e2038c2cb1c8201346ff88e11b4a00ac1a487c9069a385417d82f92826398c9ee885525f644b409e8e8f1cf225c428d8179290a174473f40519c8201346ff88e11b4a00ac1a487c9069a014416580c700e2385417c812700ee398c9ee885525f644b409e8e8f1cf252144b8979d1cfd01c61a48070818f0d241a682fb00ea0bf2028ce4111c236940288075133d01460078051002a39043e6856b0aca38544cd8e91137a398c03b80c713be31c46fb8e790c8e1efc2f682cf1cfe18cc72949bd9c2a18244cd8e911c8201346ff88e11b4a00ac3e587c9027a39e44de8e8f225a211c94293e1220237dc037851b1b7e1e1c11c86131d1526f63e387c90f4651aa4cdce1500a239040268dff11c2369401582d126ca215497d912d1d1e26f403b8e63133650aa4dece4111c236944cfc1311bed266e94489d291c32384715498d8f961f1c4c64997809a37fc3e587c705160a5c74787ad2f5126362f0873692ef1f2c3e496ee92e301346ff87c705160a5c74787a30d4d257e30e980a92a724246ee494b8c261f2c3e488fb0f0e13f41f18403303a39fa470c94b03aa39fc47089531cf2103ca058e5292a723840ea8e7f037638544a58e41009a37fc1a4834d1212377499c8847250a1e546fb93410016010472983f91cc64f9428c82fb025123860ea8e7f037638544a58e41009a37fc1a1834d0026001c03680691cc637dc1fc88e11ca6215494492fb05824ce4703494b9296254c0ea8e7e92a739040268dff0ba217f44a98e790f3618bc47388e525f64a1499c87951bba51146fb49538bfa01346ff85d11c821f2c1a187c70f920d344a98ddd057e4ce442392fb250a239c3ca88f1307e37dc747878930aa146c9c6895b8b561df24a9ce41007a24249a0806d1bee5234731494b8376385224bce531d0a01346ff834f0ad60d0c2b28db7045a) (q (ReplayFast.packedGroup 6 0xd865038a4b135627c453e8a51002a007c3b392c30af6522c41e888706c2218c714837b2b6e263a70ac103135538467088e1520e610348344e1587f610048354e119d863b041fa8ec4940f384400f800d0216151c00a89ab140e02244a180811c12040c74a80a3014a25cc5348a169c23250c00f800d020a38444d54e1389ca1682708d5ab1c22029450b4e119c1215fc5398103001a00540448e950102281a704c00d003602c453497a09c0f0e4c4ce4e0586be218a700c00d003e05b40b396f08aaf155c1d14dfd82062592249c4e9092537d650e8a2913da56fc5174de58c123e126f1c3171b9b028c4c04dc583424c42547d845151e2a4c3378a969b83370476e90c5026e408a6e0cdc11d8a04c482f4dc1825a04ac780478584ae1e141284925924a233a572c7eb15c936fe6f38f0a9b73004400380b29b630f9cab94daf834e5c426d6c579014a50b26d2c4c90b2936862f092d681cb53e40724d9d8a6616426caca150ff11dd63ba876f0b7d363629995b28aaf155c2c84d8ba4f249b400b4d67adca002c9a04d33814659e4a814cbf86b652cc1d04c8d87ce1492645c37d1a65321622b977898e30d647198016986703f4c114a7d86fa29e61aa857b10c529d62bf8a7389be1682530c3710fc1296e1f384b094ab15fc3fc8a150ff5293e36686c70b7d009e2068026948f00ac02b955d2845087e107821f06a128fe30687150b7d28e605e894c945b4eac9cf4a2b87fe133c45a941e9437587ca7946e586e61b946e592d10d0a16fa50ac61325a2195c0864a0d82060c4cb0f814693df195c30a85be93cb151c32587b493bf193438249d3907624544e749c78af650b44e38678939f5664aab89c781321994a1a49c3a52238a24dec7831ef21df2007c00f2c1d267e007970a9337003cbc84997801e59ca4c6c00f2c611b2600786c892ef003cbb947e9801e1fa24b8c00f2ee9257e007953e92a7003cae7494b801e5622483c00f2dc523f6007971c91eb003cb8f48e1801e591a46dc00f28352276007962e90a7003cac1484b801e577a40dc00f2bf51e3e00793ec8f0b003caa14681801e1a023adc00f2bb11d2600795168e8f003ca864633801e548a317c00f2a15187e00794ac8c0f003c9b345c7801e4d7a086c00f021916fe00785c68047003c0114497843a1e12248c03900762e4423092c7078e07dc44d928d101650ba245c5f92abd121606d935289070c7498844398bf21734a2a43c58c1201949ff95c713d10d262b985870b7d0b8e0a8852a855b01041ea429986fa5d74a4a4253966602ac61c4245848a094c598866f1671094e33b8671187d09166218b3d0ce6319a0cfc04b2751009e8939357004d06760349400818f599444340718af650b2037c5fb13d10146c148846806b091401a8e63009a37fc2e8819f1cf2100c0288e910a061e441ef405180e23a2c01a8e63033e39e420180510f9201bc1e28e1504a616ac063878105960bbc3ad866c818f00d473180711d16067c73c8403009a37fc71585fb00a213f439381d1018e00ac6d2406f880617ec0268dff0ba21e243d2862f1d1e239c47292fb268a546481693f11bba37dc6df80ef05de01bc42981291c2a13f40df95451b4901c601a8e63033e39e420185fb00a21f2c3e48569033a385430b8071257a0bb40df87a50f0e369474784fd2a8a4ef447e419d880601346ff85d100ca0674748953d277a4f420cec065009a37fc20185fb0ba2184c1298789307e067447282cb268a252a0cfc19f092e36920cfc05100e21eac1e28e15006a398c2fd804d1bfe1744015840704a616ac3098e8b2aea39b4063910b2a89031e0268dff0f9a1f1c44f88a525f623ac46e89e903ee1b5c36c869f1d0901c601a8e63092e3694203804d1bfe00ac74885fb0ba218841da815f0f8e1f240388e1509164e4c3c482e3033e0b2c06393dd0cda3a1442a885b0e961d1c97d85a91a3619ac46e419f806a398c203804d1bfe00ac2fd85d10f92067c156874f053255149a39342855b19b43a58c8e853307dc31082e30f12101c0268dff005617ec2e883b502be1f1c3a787492a8a227c45292fb11b623ac0bc866b13d20a2c74286d725cd067e3e387c91a361d3464640c78f961f1c2f3873680e32384028403580a20d2473c80c7006a39fc9d193db1bee37740eb812b1b4900d6028819f006a39b420c8632806b01441a48e79018e01346ff85d1055a377401a92fb11ce212c47780711d2212847458439090a0a646db44398bf201346ff85d10c421f343e3954d05c618ac50686d71bfa3a1214cc04d1bfe174423084831d0a07ec14c42ad809a37fc2e880c7069239e42b5856526ba17a49918e8508c20ab46db849503f605dc42588ef0532187a156c0c72646067c2428e6d083236940dbc06d2801067e0268dff0ba2031c1a48e7900e23a44028856b0aca067c0db8df7055a00d46ee935d0bd24c8c24a93cd28023694084802b285d0ab642392fb250a239c9d795791c2a3a3c0b485ed0b4500d60268dff006a1f2c3e381792a320a2c74787b1271506de1a48e79018e01c47488051009a37fcc0585190b5650949ae8e8f1bba55e49809518833f125c6d2819f1bee5bfc06380711d2244fc74793232af2128c24288eb1b7e4f1c6db419f818e0d2473c980b055a12842d58e1509463a2c4838dbf221a) (ReplayFast.packedGroup 6 0x591239cc3051262005c1b7888724ee28ec4628972848f091c52589ab0e722584182836f147626c44b947398b76171418d877e848f25542d9800d003e17141238739020a385472c9094848f56ec1828359001a007cbbf81070e460e8c442888724ea2944a4a8553107a0534123894292ab0c1400a8399001a007c3bc832d2efe041c391897d12850b5e2bd835907422524af74247814602944b7415d86de267200ac15d14960b5c4b089c112aa58fcacf801506de26ec49b963f1a6e0e8c71289a4802b057452582d71382567c4b0857b06b20e642dd8015003e17140b383750746221c41e92772e221f4c07e871b058a1244138831b0f0604a43fa8247274d25560ae8a4b05ae27044b0857b12aa26041b788c9137d25562bd8a1b12a927064b08313062e26fc1b789812b3e29c4af0895493635a1446249ab93563854b2f472382da059ca0447218f561e8c16242d782ba567c0ae83970b8a0e641b087c90b6616ec0b6800f0172005400f92c3274e065c2484299863637120aec15d06c20b5c1828e0106de1c8c4d88a5d130a162418689e30e421d0c14c49b18e4605741b082d7060a059c4d0c57b2f4a5f044a4c71b110e30cc162472382ba0d8416b83051c020dbc54089891292566442289210e46231453b4723801a0054326977b0e4609944d0895d0112596c2a386772b7628ba4cec16d02ce1fc61608d99057d0b5e0ae83610b7605a42e2816d05ae1d0c3c3831d1c020cf41b782f90fe22a044bcce7d13112526051895c8fe30d84700836f02ce224452e8589130a059c1b0889106fa38041b7833d02d200340b5801b129202c47c595b902a222147a392750fe21aa411c825b13392526051895891230df41ac857b11210b5e0ae836106520b5a498c37d06b205b40b3857b2ea25aa463842d7803e00540ae83610e4204a41ac81671c020dbc16b8a5d13a2297c2bd837911235d44a518c7085af0d640b4816711222a044f389890f8215ec1bc8117219a427485782d7073622144438879107a07e4c02489186fa0d640b3839f110a221c93a883d28da278c4b386792b3207ec891472182d20c744a4415d86b216ec0ae85c50efa2874448837d0e4224c453d8a590b1225e453e80170cf25d4444285d324ea1fbca4a86550eaa1d44aff497982d225e2390c5c50b761df40b4872112f30c144a4ce5305fd1c86448837d0e42362c52e472191220df41ac816d02ce15ec4e0975118e21c6c39080fd13620b1c1b78979143625224e0c37d1b1522462e285bb0efa2a0453f8891062e29fa448c57b02d6059c73e89891d0220f493b95992aae224404c86651cee2702740c35902d205b4443839f06ee0becb1f831b138139f62bd8a1b12b928761ac816d02ce287454089e714fe3a041bc83c12ea2221c38d8721107a2704b8880fd058e0dbc4c495e512b928761ac816d02ce0df47418017110a221c93a883d24ee39f493c8a5d0cf25d44b8895992546199438d80fd013226c4163943506de287405589789d073a0c4eec30d13b93a0e18789e313a21d2ca714e8193ce0c3c53f4e7d94b251b44ee4e7786de08b26e6c35b2bea1f4a6aac5b30b8a0c6c1918738996b14f4a844b218a6e1d3c3ce4a6b9e5e439c0959086834b16040d24a438ae616424e5c23922991246248894290b31f0c0f386b12505124624888590d3e0ca41b0815a9267028c0a3485994861fec4e5893310b20dc43fd8a6a921f1e7448783a294d716ec2e289610efe5c4c528493392661244182897d92e6587c4be4a118afe563a4bed5e51495259622581d7089125863e48397255924ce34f89f090b31fec248869f06591fee248831b0ff61a7c4d18969001a007c00d80b1020a028c42c47fb89220c6c4998a110ff6003400d80b12f291fee4b28355071e0c144b0837b0736221493a816902da1fec4c495bf12f204941818743292a154c70247fbab3e0e3c0b4897d2b461fec1c782cb05de4e9c38f914f095a3552508c16b196927de1ab89eb81462832499c491063626fc006801f003602c46e6810510b3040c7aa449196425d6c391869f1cee12444fe89eb0c9e111c21988590622271434f89fb12d217042d9816902da0e3c17c8151024a55cc4fb86a113da14dc49944919cee2c84bad872302d2059c73e830d062e28443278447087e10cc222895514e229aca1590f52296453485585dd099a1314248903e94d7059c8c691072316460409d84cd098a1774826849194d628a424892f49cfb2c8473b975b0e4605a4006801502ce022442c864f087e10cc22289551cfa29c242cd75b0e4605a4006801502ce0224223843f086645d48bb9103229245ec2ee860900ca14dca3f88589cfb45d48bb910322925b348bc4e77aeb6003400a940c9ceb0e7c487879e8d3f0e2434f4e738d5221ca34fce2b02d605b434f836d06a11a7e34f89729ce31fbc36d85928d3f1a7c7388f9d02ce07ec8884e71801a5fa272cca4b135726ac3908a428d3f4ab48d2869f07565d6a34fc3ab0b8216cc34f800d002a39643914e6d82d605b41b583509cc70e241b692ac9cc3151cb414e5f8b8216cc0b581672f421a741164e5382d2005400f816d2e6a04a2722d3032fd50c1e18383a29c775f04712c887139f20f493b89ce86c305641b04b2182d2003400a816716421c8a503c4eb2c35218e0b4816d1c49)))) (q (q (ReplayFast.packedGroup 6 0x429a030c06127bd05ae99e87e082d304bc09d90b682cf04bc09c8ed4801b1d94006849106d638ac34f83a72db104161c19280803f2054be0401b815653acad040158aee32fa006c00d002a1b140b4816b07265c1a00ac00d05ae005400d801f04ba27fc11896971c0e059c54080d50209059e0b4816b0b0e0df41d0888501aa49d4a5f825a820b05a40b583952e11007e00d800d04be0e644ac401b802a04142c5800d126e006c4fd825f003d006e00a801b020a003412e826312d228042c38a5e82bb0d6c2b984cd0ce249ea082ce5d0029006e96f800c802b28e4006825d05ae006c00a896913f624ecaf089fe8037098c006c00d04d20574082801b05ae059c4e289e713c6263c4eb930f002a22144ea92751415059e0ad82d7003605742e085bb0daa041400681f70b8a005439b8a0102ce05b4159832913fa1dfca38415d82ba003416b815912c20dbc0b6c361048d059e00682d704d227fa0aec15b075a2552082c105075a25840ae4105820a056a0aec5c10b76006c36a800d05ae05a40b683af07520eb443182fb1cbe05446424105859600340fb82d702d2059c082815d03a2355418d81d31cb245c479e9251228a17442fe8a46848f00544ff824713f90576082800d05ae056400a89ff13fa0574123d63f13450416006824706c1006e135800d801a006c5388959020a2534138893b12d226444fc94d913da02c42be84e92b221994a21494d801a006c1d483ad02b24ab4058894d133a25ea082ca71020a256616b800d003625644ff898507520eb495680b1133b028c6db476594e227c2082ca71126e162c00fc00d003602c400f815b075e0ea41d6899d255a04146db87651bb924de006801f12760ebc1d483ad133a4ab4082893702063772538c2d7073200540ad4a5f899a60ca4a1c573197d0b5e16b894294bb0e4c3574a5983025cc2528d5852a062dc23f4c36d0fd1292e2c087e4932f1c1432b870681a306244cb40cb81a2032c011897717c528fe32682651477078401f81da91e323c4980912c945f0a0c07d4a2d8b7a1a82037c40700dd12162008484945305442924a238f7260743df4a1d84c24aaa50bc59f242d28362f085df0fb9277600580070251274623785d702ee5844c1e49c986ca5a143ea4107820e2e2a4e0d06102563c0a379c6f31f25087e026821e937f10b40db40218b0e00821e5c037079526ee2028de6934f102c4d349b982da28fa4d9c6e9257526c61b597228b4f0ffc2d345b1868616c22d1c1690b4526ae0268dfe86bb0de463041ff86ba07fa0a7c363029d26960b0939693435d1cb62499f92a6267a240c355090126561aa89b89313177c5fd48c1862223024c0c3652bad212e18e884a92fb0134b00497984de26ca05fc373017d23d61c888f492e71dd43fc496f86da0e2c4ae4967850a1c624aecd95264d09661c5825892ab05ac0b687c907160d42357c7c70d5d25262bc942c8d3f39b434f43778b0e53f216bc2d706ee056a448c35f2b091c8e1f38a2c856f0adc19645b38ce6514a16bc15913e20b5c391857f0b661714448868f2d121f741b8873c912322441d18887107a5a1c50b48918e46255416b949b0e4638243e3816b112224c61b894bc8ff71314932968685af0e64391857f0f8e171449883050746221c41e82d706a60dcc1b8832d0ff609c4adb812512924b7cac28df4929356ac22b935b0ad90b5e704816b02ce0b5c112849085af25840b587c702da0d441cc87230afe0b5a498c3990e4615fc3e3816b02da24c44b08351071e255416b917e92633824006801f06e60dc408288911c2a419a448c01f001a04140b38de3062e3e247b38295137d1d960518dfc8e730d64506473793f626443588a008e4753041b043778f8e398a16bc33d06ee0e4c1c792d104e21a6c1ac83a1110a221c93a883d2d0e26545118a291392531c51742b382ba26741b48968848f0dbc18e8e00820f20f44678d8c802b003400f8015048e041c1598e150a8639642d985c50e6e4252159ca4b002a091c2a18931060a16cc2e28737003e003408387230af625cc50d8942848f005412382b314961ce43b2816902da059c16b8891133a252419e82fb0ef225e24a4c1671292259c4a789b1139256ec4eb494986b20de4bdd89492ea10b5e16b8955862e277216bc16902da059c4ce833d2e060bec3bc897d05ad24c62d9800d003e17140b381072c9d1d9652582b313551ce652582b31356292c123815c8567292c1b082471c020dbc19e801502ce096415989a113110ace00a824706c2380419e836f06c2059c12c89a112aa56ec53b95e112b9091e123801514960d84182800d003e041c39c82b31262396c5284247848e26ac5254247848e1d0c3b295a314a11d961828017110e20f45258943060a24c4af2836f12e5091e123801514961d941b0830506b2003400f81070e721c6c15997511d220ddc956473986c205b40b382c7067a09641b0831d0e711d9652589ab14961d941be824712dd25f61bc837d024a279a4b7c3050b66003400f85c5020e1cdc39195a312f11d961828359073e5d44443871b107a5c4407e89ab0e46271c4b74247802a091c1b0831d0eca1e945258739801a007c39c95bb020e1c8c4b7ca17129e25ca4aaca2f129e262239cc57b060a05ac0b3873914ee279c4d88379131232fca16836f0cca) (q (ReplayFast.packedGroup 6 0x31644ce95c1171634bc6b7883b029e49d413687ef0d525c3a6eacafb17e615d41c185870f860e241b48dd51ade14f4a84950119562e1c18c826d076137561c4814f1b8b09b4513414f8aea2fcc57d8b8703ce540c1b180a3107621e46db8c590206053c13a8cab064209bca8e4db7871236661b489789b2b297c6a44d8b9ad625645c34d5584fa5292630c4cd1a9129c61b988f494a719dc00d4a4d9b9628ca522c581254a115c34d856d0e1e59eca2185ed260e28f600584fa94671fe43ae87648fe30dbc0be827d0fe1153e26c854e944b0df493794b894130e4c97249c5862e27124f9c3592fcd27c61939776939b26c4507807505c926b61b4827d06325f424ccc64b26d525d63b186e4928b0d6c446d46924da54da1dcc3f1002613ea1dbc88d2f810ece73295c4866b09b419a401f803e0ee41db83b3149a2514acf89990aea0d9c51e84cd2bc2373c2ca8975135a233c41e92772b325c4494587d512a3026407e893f8e361994b0943b3876e0ee41cc8999127e165446788af13e20ecc4a2493f929a266449f84c30982567c4a8493f9332567c49f84cd14490ede1db8a5290f70dcc53483d32e8e17b43ef455f8bda0f4a1dcc3b7133228cc52243b79332161c2ba83b9076e1f0c7f78a45133215d41dc83b70f86161c7f7855f108a522c4f9887b070229c44d689cd024a1db42dc487b933215d41dc83b70f86161c7f7853b14120ee41db89990b0e15d43e18fef14e226642ba83b9076e21ec46787c30b0e3fbc2c984b90a5a249c4fd49f393e626642c3857507720edc43d87c31fde157c422888706b20df41cf813b0b2d30ce363893a8abf26642ba83b9076e1f0c2c3855e8ebf1da43af824683e707cc4294c2f86325dda5fdc65925a12f8e1bd8a6697230f9c22b84d9095d2b9693a89fa9503054425a4a7f8b12303a53dc5bf02ad27ee1f387ef0fda1aa43a189fa94ef0e5c3ad4a458a7a2912519c53314a6096451949c98ce22722538c533146528de6588449079a1e3a50cd13d0a55280e310879e93ff02ec6d849f1943225344f9401f803e056a4cfd5a30a36148490f4999803e28da454c31d133d10763a195a2803f056400f89f287670ecc1db80a50af211d21dac1df075e077200fc3b5003e28221dac41d062e007c5018a551152166c1da89f113320dec4e343b5947a115c20e8789003e189c01a94cb076922a620e88a92b5624fc29f89fe93e3007c19c8a4c876b0ecc1da895d244647bc30588ca883b22a450c8a71083a29142a18a77149a567c4a28a3314a616244f84a77803e0ce622b84e90afa1a3c19c978f0fba011c9d94a71883a22a4add8a18883b1074501c8a9143127fe454801f140602041d983b513fd107651e89452b56007c50484cb0a5a136c2be8081083a026497a9121269e3caa52ac4570afa56dc06a95bd12d21b44bfb851f149f00d42b64a018af238124ffcf2f2402524490f48a9803e2824454894493d70dec70248a9897e27fa414c3d507a6001cbf7450b8102390a239c5ed0fb9107604083b3076a039c20e88a91051007e26f801e8783074c0e88450803f0f0400f8df314990f0600f8a010a5a151c2a08945148a11cc1be83c1146511ce5008359149a294c2bf839711ea02fc1b8897513d626b21e0c3b9076a16243a5850b24f1007e4a28a4f0a82151c500857b003e294c52284730f920c5cb1f8a1b135a25d471283c0803f007c5194a4f928a293c5008a550afa0df42bd97c1197e221c33295f1107a590252aca0106fa299c50c4a4f928a3df4239ca53149e11cc50c4a4f872e5a2c51e4a4784fa28821e0d30f0782266494b89cc803f15ec3e083b9076e162400f447387660edc26284729473151cad54a1588be112422780410b7d28060ac89f293ff0ecc1db96870af237524fec317002d27ee9fe96f493f315f470949f18af61f041dc83b70abe21fc42289d32d0e28624f7c66f2aad11ce3378472803f007c2af49ed872223d24f3c36926c5278e0d08323071a4f0cbe6825a93af56b4a3b49d58fd62b624e2c53d2fc9268e4d1920707f6488a4d1c413080e47ba4cfc27d1c6d26764b792cd1121262e2bb898a93370dac4bc4991a9165ba4148435586aa040cb4f498f86ce4b824c2c57f0f621eaca1e87e092f70c241868c2492ef01cc9b5443f808210fc9d4497380862e424b8c25d1dd51bd637a92b682db00e40b6496f8ae2262a4a6c38b06da16044a6496989b61d024b0c5070a06430a4afcae5185d250e09d8ebc911b2234459888524ea0df42c385731ce2250a00ac66f0029257626d943092b31334a7f4955820630b24a9c6572f2d1fa62f38659048d003600687e881970034065494d801a25724a5c00d12dd24ee0068972926f00344f74907801a293a3bac00d0ee923f60068a148dcb003437248f5801a295210ac00d042923ce006899e91c300344cd48db801a5f8a431c00d1ff51b2600686c88b4b00342d24853801a25da425c00d12e1206e006895e8f1f00344a94765801a252a3adc00d120d1d2600688fc8e8f003447a4737801a238234fc00d11b51a0600688528c670034425462f801a206a30fc00d0f1d171600686808b8300343ad45bf801a1d222ddc00d0e8d1246006863286c3003431742d7801a187a159c00d11e50436006810c848f00342df4023801a008a0b6d57d0bba) (ReplayFast.packedGroup 6 0x174c456498bae2e4b344c54d8badc224a26a6c56d0e2e13ea694cd8926d1062e1be818a915b22b49fb4cad95f602dc5d38f9c992720144614c598ae6164c96594c297eb20f49394b47970a1d345a342a184d60a82109c20704260d425dacd311a5a1d346494ba7814a028c5b44a1f899a34a2050c0a11a9926f636284e313bd1d963398fd284c319343db40a1829e1d9413080a1174e2bec36989bd17ea5f041d183172b2257846b886651ada193427482650e0d26f671d8b888ecb2e9c13080a115f64b7c5da80b72b6e033c42989bd107a221c50f83a32f82068418d831718b228fc3b24a1f87465f0450f4bb5a5be2bec5da857b24d62da45a3830d1b59315e18b831318ad09860508d11195a053c05082610afa136c22b8a5501aa56dcab996c701ee15b43e5884b0d3234361e68f7a995b053c050876b04c12ed61be8379195926062e989038e4a240c45e476b81aa56f2356c7cb2625098605081ed0d5a098497446ad81422e9c57d963718b20df45338d1c81432e9c57d814f0d5a1dac4c08b1f176a02845fac887107a57925dac57b24d6286c1bc8317176a1d9c5f848ef8aa6289233dc67b115b23bc4564a3d947a244a3b5c14f0d5a2e9c5fa89cf110e02841d1876b062e2fc25facba70d5a053c4c0ce25261d1dae22b84db0afa1f2451c85a1072e1d9c2b695a31cd21eac519875d0d32448427d8f7b01f24be410c96d48d5b2e9c57d814f1a1a1dac4de8841107a2184443959f0d5a4c3c5ea46ad97ea2604be08b88803f007c35649a5803e2692404c01f1011001600f8004915b007c45648c3803e230a2d4c01f0b5122f600f88bc900b007c4024801803e20025fac919163d1dae57d959f0ed62fd468e4d6f83de214a5fad687107a221c5f18bf113fa2fd23b5cd1d0ed62fd46b4c37d14cd1daeb43883d110e210441580a50af60d6c1bd8e0513920e6cbe08c5b1a1e0c1418685470c96318c3de9403195a1ccc3b588f29a1b2e9c57d8d0d1a562f8c5f74d0d95f634dc68e4ba7974e336a654d435296a4bd2631c5472ead0cd61b5833498c319bcb804c599ada34dc6984c478206311a62ac26d2e852fce01a913c974f05640a743338d6219bc26292990dc60ccc197927e970f13ac711498183ce26024e4c08118c524762cf8f2e920b167c900415d8a8e29ca050d30f2f822fd200ec9c50ae6605c4e4815d13c219c419b8313123a247c430881111665e64bcf86e7003a02842e881790bee14ec4824a1f8626316a0c5c37b17e9059633b80a7123a247c45888b3143e11e20a7c15b1a8e059496f8165029e2bec0c58c61170e097c1b592af119e31624f8c25f13e12e1e5c38b74831705940a78afb0ae6062cb3a96bd0eca14f44de883d119e16542c884c30b0e34c24ded5e52e2e2da23b2cb85129e34b2385c5871a5d062e13392e9068226da0b2c14f02ca062c3858d4b2c7e311a385c18b2e762bec6308afb0e16352c29e8cab0b291c2e385853d18c21654467883d2bca2dd2385cb852bc235a2335c4d90a96464a149d6191379062e57d973b031614e4af08b7483174c843b387c107122bec5f78ca906ce19ac14984c3099234ac6868765079a191c399870b0d32062a385cbef15f62e0c0f381851a661994af1466b86fe2e9c62a883b04ea21e40f3853917050a4e99083890eca14e432387670ffa2bec5c197d7270e06141da80bb2af64e9a0b2c14f15f605943358573170e0a4c5f98d6d1ae21334c0c8cab0e152fce63085870ae62e1c149836b0e16164c4678bf30a7a54246b789b5176a35ce1348e1a9adf295c6544bf39ad226d45f8466b9a9e161c5f98d6f0ae619ac41e88cf2c1616426b7c26d2c16161c2b98591119e05f435e4d2f8a7a54025f9c58716ea582ca80416595f62fcc0b28d2e9ad713342618d2a9a5f3184385c5730e16316c72a8c588e17161c2c988cf107a2e9c4da870a974f2e2c62a416582ca26461c4899a8e172e2c5d3466b9716311a0b2cafb0ae605945c38293932213345c1416595f61e243e08d2f0b0e0d9c5ba95e52cba5644051883b1082174c335886117c2007c93a838303ce21e43f787ed03fa059438586b5052657fa697cbf517120d9c0f38d330cca19dc69884dd04de5d025f9c38917e613346978dc51a9134be5f984cd1a5e35b45c185871b2934be5f984c9064e34bc5fa8b1f1792161cb2e864b2a021c6c29687be9a5f353c2c3838316ea5794b2e950110761c6c296927528b21ee25f9c38917e63164655c8cf107a49dcacc971125162544aab4c598ae6164c2c38d4e97e70da42b9897913222e1e6ca95e10b0e35b24c8cb89163e26d45c1414f829e4b7c57d814f13225cec6b584cd1ade6064467883d0a7a2814a818c59170e02e43548e0b0cca05f419282692e4926465f9876719560dfca8d874315f65cec6b584cd0aea34bc62c8991021e4e9c05d92670a722e1a697c7670ffa5cec1c483270a7235ac57d8bf3099a2e1c0f383632fae0bd45198d33017634bc3238185270e1ccc33293a703be578ca22414f95f635cc0a78d6b185e2fcc6b584cd1ae6161c6c5825f0aea164c467883d171631641929776985f13341c185753071053e57d814f1baa35cc2c38575185e3164a7e8b8a9bab130cb3a8d2e985f15d41338a651ade14f4a848c2f1955053e6b98bf30706161c3e18afb1baa))) (q (ReplayFast.packedGroup 6 0x49ce8818e52a4cf0e143564e539ca640026e8c2973049089e12f81ed06d6089a479c8f31ba1068e50781a31ad506ae0d58a0ea4cb1654467883d0aea4994a848a0518194996693889118a1478e6b08dd71945467e3e4856c812f055c08e8a7b08be025a8b8c5df2f913df625181510aa2200c2928737015e3df24fac4c9098637f467d89f51855452e2d792b29a3316542c9853d0a76161c68c514989ea1dfa8a2cc5d1bfd45066a2889118dd259e27a89669dab12dcb2693fd26ea1492479c8f3107a3b52479c83d2b310a1615082f9050a23ca89bc3e7265128be42e8c530a45047e08f8a2e9fe706047f949678ee6259a893c1dd30824bba7e7c1cb1f9e08a2892c1cb26d93be626184c92f5a37f4640950919f5089e7068ef9044d44861b5832b04d25b62886d69d06d6440c88696d8a237441c3df510d86565a72885c7cb0d0e16c2883c449089e44160209382a20709a4b4e4eefb0623c2494991d6943f287c8674943ac5a3bbc09e89429f0716ac7c14c5786d60e240ab811d0512315a87dccb70d3943e6a258228a1eb05f4b1e929ea19b4b749bb8528a17736e4a0050b786565192739c3831ce64c7a701d4031c0542be828917b025a42ea855c65d0da9429e09890e4a0c313b47814c538ad2314c1a8503f8ad65bd401a502d89ea314cb378246a04b13342618bd88543190c15050238836103c7864907a80a11fa46dc53d19e1190632088da8edf02e4ad1876f120d33be6778d3719e5404e39897711c7140462248041089d3fee9ce86c10a2e3dba7fcc26b2e813fce0f882469f9f00ec9b649a187a617b44d04fc38a7a350a07dc5bf01f53e4e1bc8a6691c316044704bfb97f604327bfd2f904513df6b3e82289ef30dcc2b084f50fc2352c9684a5d83da29727b7c45709ba12ba781d19b2002036c77d4ef9808a4da251bc54509ba0f9c3258a3717213b5667e889118693a3e91b86d924713a3625392a89d172c1457f89b515493a2622b84af2242241a743cbe917ca34dc5e94d6b9ad602b40114e8582062ada741c3172b1539f609691d681af3f0c79480d72021304e26684c31a4125ee609897b1cfa31ea314c4cd0c51304e4bd8c12824f049c08f80229d0305f4135927098270c5c1898c129cfb0c546044e7799c24e5460e4e718a7a2bd2523c31d148d39b633182469cd714f45804e63a6b22c024bdc31112f51a1e34c8687048d35ae6b580229cbf07b412e82249cb31744aba4e53ac0a466a71dc731254938de8d096fb20b1385616387a5057d039607285949c274204872812d23a506260c487369c1359bc34e42a9809a0aa2703d4f1134e39ac8f34badad6e4682303c37d07062eb204bc1230b7e181c04b4e01826647226ffc73709ee44f42924dfd8992130c67f46398c7219141234df587da1da42944de78a7634226ead1d7219e04cc78449a38b2a53e407349939346264a6b8cf2b2832404a6b5c60728e5359614182f89a9f59342924d4b8d2e1cf250ec6911439351e29e8d6097fb01b45fe4cad8a8a2a0a62dcaf509822c2a62bc60706a12f2611282290bbe5122541c4e113f5275e3a6937128cd19a60c5866904da275a334c18b0cd2097c4ebcbe10b163752334cafb0cd202845348bc88cd302845f0858b14d2152c3348a8318ae02e4ad1818b07122bec4eb80a106da5b64177871f2325315e134818a9507162c5f080a10cd2152c57d818b2b4602e430986a9071229a44eb836d0f8e1e0c386871530360d44332820b0422382c5418d2a97c302840c5838911dd2f262c589d70aea35246a789b517c12e162ca853d1ae12dd61d3832527d12da600980070215287e095906693d704b487349d7943e35ac6b248ef84d225aa334d60b1a8d062e050815b0afe19a4a4d818b0d1e1f74274958710361daebac8f7a831702840ad866929361dac271857f0b42336c4eb89eb18ae1534477818b1a3923be06a86c5096a10bc13287048317062cae188ee93d7056c334876b15f6028466d89d70afe138c2d083710fc24b442a687350e5a16ec3c796db01aa379c68e49d7814215fc27185a12936151c4eb8f430e5e1ca43d6878f0df9275e57d8d1d174e02dc05086650d122bec5ba80a113ae1ca43d6878f0e0a09944f58fc493af1f8419e834113ae035436297fd04b527ae25f801b1791275e00d8be091df2da459a8b1f0af227aa3b5d59f0cd10f1601c85dd078919a63348d488d9b23bca79466999b62bec050815b18b61b344eb8d4f06fa19a4656876b0d522e14442888724ea20f43f7855329e62dd2656cafb19b6275c050815b18b61b343348d4f1a9656bc443883d16ea0d5ca7988ef17c119a622b857f0f8e4a945228099262e56dc6a78d4b2b5e221493a8be10cd224aa4ebc0a102b6316c26d8afb0afe53040ae8a6914aa09c4084919b20b2132c4aa46cd88ae15fc3e3856d09b61b24ad180b91be602fc38986cd120e4d6c27d878313ae4484005938e98b7347462d8afb19b632b46b492df1ae25a1c41e95ea98b72bec050815b19b632b496f8d1d298235a462d8579119132b668e8cdb0142056c2bf8afb195a02fc6f3c18b14cd32b61388cac9bc74cec16d481b88ae4cec40d486b8b7621aa30fcdcb0c3d2e16ba583a3062e2e121dec53d0779377634b8685048d3756b0592e29b2b0c8c39895dc98ef33a46738c76915b) (q (ReplayFast.packedGroup 6 0x1994aed510d98b2530c33b855b28ad440e04080e49efb5a3c67285870b26233c41e8f7d199d42ae1868016a13f35644da8d60a0c302ac545502d8aea165446688cf24ea20f45aa902d19b25424639502dab426004a338b589fff161c62c4fcf86de210a7ccc37b2e953df6ad08b509ef30dc439a87de9df314f44b1c58712c53b5629d89c90ae2209c41588af11a65322743c8cf29ee234a739cb970cde2e726dcc37906f62eea646d5a11509315eb868733048d314e9c2893697eb0d7c7cc4bb983b6427c0f04badad025db25bad2af159d160e96e85830a4928bebd78af4908749dc4214a0595522aaca6d8a9a93eb14f458948c7918e12d2388c3810e212596742905891f7159c50c447b8b1611ea479ca9d155232d455648c7adea0544a19489780820f6a44ad6f5096a599c2b381511431210ea548bf48e230e0c54e46d58d62385a04bd69d012e5cac0848e8504d2416224ec1091d0a12722c1d2dd2f0912763538b0126b2425223dccf909da1544918422187ce59fc89b93ab2155068e58784c115f1025e04b96bd093a5a7404b89b101aa0dac12f81ed1086231c1c3847b141e068c30b81b30e220884123449d812e03542c1969d06d6025c50789b1037e0c940f6897108f64b7c12f8387221a0f9c62986a91e0638ac25c849d145e15b4296856f24ca478a2c1d69d012e283c4d8825f037e162c83044e79ffe036c77b420da336453c8c891a52312225488841818d26139a04bc20d2d3a025c886858307ce2e441b582690dc229a41c4972902a20424353818118661b5429588fb279240c43498c5d0e6d1b561f384d9172213dc81687370c16021c1e7844c83030f3434c81810c9217ca2c1c20d2d3a09a404b910d0b161b54b87826902a212b42c195150c26442a36ad10d0b16025cb4e82690aa20dac370820d02a202ec06990cd112e1b542518f7d1006545434c87370dea05fc1da807b2d6e039244bc4cd0992340a36ac58b0aa25adc91845838aa20dac13486e102a212b447985251866158434c9144841b025c6d8858b2d3a09a488686d4812f08340a885832d3a0dac88183890762025c993910d0dc25ca444b8b7503ae1994348870509c212e4b2a858b094654543a18d19119e20f493b89652b4a0cbc1c083830faa2eea4b2d5572281225e8818583012e5d8cb4e858b06d65ca488186e1041a05442c18097264e44344fa919b094654543a188972caa2594ad2838107062e7c5028bb892cb162cbf8896494b7373c63649658aa234240408f2e912f09e4723420d8b06440c10684e1221a162c36ac551175918f68a485288b07162c2c181510daa18f42768443191a15842b480871bfd18f6881969d012e4c9c886836b0c791b56b4e858302a20dac881972902125bf231ec6e12336133426186291a7e325c2ba8cb48b075a741c49103012e162c5db845f14f608342768087012e162c5db91032d3a083424d838908be29ec0ab812308ba56b41b583b12d42011402391030b1613b41f984b9021e0c14b4e8097264e44341b597290b063b54977852d2a0e1654468883702824624888956b2351160e2ba84b90ac6077431e844123424ff46a3810d1ce63a1a106c20d1e050b8e32b860b0dd21b5210fc5e7058d025e881809709564434b4e858b043e296c4b282e30d7e193c37f86910b8a1f2c27a85830ad90b8e1b596d906d61b849e488fb095a0c945ba88971ef20b8a4b2c36b095612b4252838b0ff230cc1d88b750bd22594289919f0d2e160a5bac36b1f9d296e04b969d06d6440c370910d0b16296cb9d88f294b7162c8868097095a440cb4e836b043e0e240a895150c260ec40eb8067011205fc110803b0452010401e8025094a07dc67c86d5226630cc2e485e72686213c97e89d9a10247ec91b923d13b2485a10fd69d06d6440c10f96d891e7054425688f30aa213d4292421f812e5a741b591030dc2093c25684a5043e296c30581cd0c9230cc110864f0da9296e226891103b9087e04b969d06d6440c37084ab094a443410f81cd14b65cec37486430f1e16c411484f5276215b40a8856f1df224ea52dc21f0c16025c88184a5221a33e432991712762054449dd08121ca04ac795421f812e5a741b591030dc2093c25684a5221a162c0ee8181186624ec383878f074e054410f87152a2924ee2c593c911e712b447d86ef82a25452108c53d1a45083652d8e52812f440cb4e836b2db2084404b86ef03ae3c0a04bd69d06d6440c37080971b72084423b80992e525b6449d84b909c212843759401224e083497f85b106d61b841c48a2f16ea14b4723899311e524ee6dc870714b64492108c58b22065a741b596d924e613b4108860b039a192461986d5044307c4b254211812e49cc250858b09da36e4b4e836b2e52440c370910d1276088410891270886315c9e4889711f63de42914c5786d61f241c58a2e9277025c6dc969d06d65ca488186e12db216c449d9127008a060461993c918ad30ce1c58c32a4e7025c8818a5b1e054496110912694b736e45d4803b08be296c044493b8076449204bd1032d3a24ec04b86eb24e5025e1b5822b04520d1c0bf80969277440cb4e836b2db249ec30581cd22e208941a381f112761b5293dd69d06d6440c370858b2db249cc276927b074e055c04b812302fe449a93dc36b0396021c1128347012d) (ReplayFast.packedGroup 6 0x2c4216ac3e7070614f48a297832a121aa43a182d5159d0d962c38365298619dc48a834924ea14b4541918685eb059426184c1097612e42b8969d012e2a145468a932e762a6417a86ff15290bd61c183e7012e14f48a297832a121aa43a18a8905ab40fcb3f96f52cce049447d4165813a15c4b4e816505aa0bd431480a70dde2ffc33988231daa300c5e78259180e25bc469881107ce2024371482397fe15c42c5853d303253ec4678e0b017622bc354847908a62eda377c571221918a617a82d5012e0274b4e8aab1142096441142f585aa059404b809d150a2c8c69b8b2685ab059404e969d0c520b543778259118e536417a8d84918f096404b8b971a6e2e72377d69d013a059416a86ef29b2231c29e82f51b01231e2b888b393061652377c2d5012e1bbc5be48958a7a2dea377c6ef1a6e14f45c946ef8b2a225446742d58c52025c377825905a91bbe04b86ef10460bd45864823a986247c45998190fc91bbe04b8a908c53025c2b88587136a164c46792770c5253fc4c58b948c532c34a618a9282cb025c04e85712d3a208c46b862904b2231c60386ef02ca2ca2314c823012e0274b4e88c72e7618a46f686ee91af5cec45048c7813a025c41187e71142161ca7f898b164d22867ff8aaa9047025c04e969d1046096445088c711ae0ebc5b294d90a76346a46bc09d10465a7412c88a1118e025c2c3838312de23344679275107a32b45b19584918f2c142b885870706164c4669275195a461a450d69d1046096404b809d0ae21654467883d11ae231c2ca88cf107a15c4a798389012e3664b8b88a0921b0e241908a21067e25e246bc0971c3e2a42452ca8911ae2b3a411c0972d3a5cec45288231cd6351c2b88587070625bc46688cf24ea20f454194f30a7614f45b04823ad3a5cec04e8822914b5a74b9d809d0a5a208e2ca88cf107a025c2b88823114a231ea7997fa914b1654469882b119e20f42b897830e862294a798848914b0494ad685b9017657e444a88a1933a2cf244ac83d2e2d21262b8898b169a54245cc48238b2a233c41e80970ae21d24bc187430fca258c41181250b7256846e78a8690472a244a78ace8fcb2a544a78b108e4f14f45f346ef980e530c59446298a7a3012247c5d1080e212219dd19713963ff208fc125023e1d6a04ed69d0676027411cc36d146103c63948246813b03c4b5b80f1013a15c411c84bb0986025c6298a8d0b0e39942c8423981e2162c2a8969d013a03c42478097016e1f1c2b8858b24623f3425283892f060e0ca5587430d5218a4ad68157202e391411c85610b0645b2314c4a30ddd123e078858b012e1c9c05b85511f99110e29d8bc6888314ec68140f181e20cec1d7c4e10dfd0cee04e809705720cec26084c315fd0cee2c385710b26233c41e833b136a3234a798b1c867715c42c988cf107a122ca7f8b78857315c44508b05094a2dfca7994ff1082156c45884790ce63572078c2b9098603c404e8e6b012e130c27083e70f8e15c48a485870b22233c41e8c8d07065e0ca5587430d52225215cc0f109c20f9c04e8571012e02dc7e284a50e4e0e0cad2931f0e861aa446340f18ae2025c1d7858701e2130426186290a7a1644467883d091503c604b82b90ae20ebc2c38593119e20f404b83e701e20cec6468727163a19cc41140f1812e5a7405b83890ae20ebc2c38593119e22bc41e83e706da1f1c2c58383136a5e0c98f87430d52110424580a5091e110c21a890d0f8e56b40ab8bb72c860474091845308ba117c011847903ea19941a887e501e24f8c155804e891f0f9c9cf852902a25932245d5a1152511061f38894875f02746a3809d11421654469882b012e0f9c1f9969d094a1d2405b8fbb1f8a3f34221843508823aac7d98fd1091e173c45288eb07123e741d780e31f5202ec24581570a363f62450c4c30345208e70588098d523a1a3a4ca9913ea387a393c0a52a91129605280ab15310cee553950116450b5654c82f5161d03a684f8be6813b5a7412c809d2e765adc23d409dad3a252c99982590ffa5cec04b80b70572027425c84c1098644dc5658a93154e05441bf95a103ce02ac1b18f7524d23e346da82d50675027604b83f307161fe4993809d094a1c7c28d80e8857314f45f38b7b05ea3562074c4fd133e45b47e6901700ca1c9c04588a110460294061409d87ce0ae41f9894b07161fe4999932706da1f1c27e9167226e3f1490b816100ca1c9c06980cd02e2227c4538351259e1d240848d7f210203a40178e85013a20223a4c38b06da1f1c3a48f79131a177c2f48b3713b1314e6fe97b68c5318a462d49d78702275a00ec4cd003930ce2bb8c6086ab0c4c1aa46b780c61ada5f0d3c918a506061358180857330cc99342a985720aa24dec2651379279e04b8be0870b0e144f346f58bbe1bd250ec373143919a604b8668a47b109ca48497183da25c26d0c7a11b410a661c68298a3c7097cbbb43cb8bb20f2a35bc6090d6d16c62d8960296430c445904d3386c634ca2f8c40f0be1041605d8104844359fc11086130e452ab61bd837d155945262618b04942b0dec1be8bde8dff15141f3864b2d32285488d844903a2225c2f486fe9b470d9c6d188ce942b0f9c2a2864b09622854b5651458a7a52aa8a0c37106c21f827ffca8515463ffc5564b9b9736253c6a15125858e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b82457c2630e2222bc2b8898b1ab626d45f448af8b0e14cc2b8858d119e0dac457825f1306236a457c5870a6615c42c688cd24ea233c72888af064222cc58689b5155522ce93b89ef1aaa2ae2457d2771166295c457471184c614cc2b8826d125a12e426189650d22203438186a929565af43884965925a098c29984c30b0e15c42c888cd119e49d4a3696bd12ca0cd46d98ace92cb36cc459492d84c60d94496880d04da0dacb6c8e470b0e14cc2b8858d119a49d4a3689650f6246824b2c5330b161e042a5924b0e96328a496c26307122034b5e892c844f07b493c88d5065e1aa41a482570cca089a496c5870a6615c42c688cd24ea24b44cd89389297262c4ce8c149273233493a946d119e20f4ac2898b065e49e465e492da8da14cc2c38a9d2dd639445668dc5155d236e72892af157920361b5880c918f08ac114834b03de05fc42982fc91672aacb758b10915f14cc2c38a052dd6394455d42638b0e15c41b28afb098625bc33488cf11a602dc5d3883d105622bc45989b5118e0354ae982632d41231ead08b1e916753fc5c148af95f619a4050836d098622bc51885870f023f64a7f8b46915f02841b6880c90032004410414982fa43d40a482c490e31c6c59046ff99ce1d2c63d46ef8c9a1ef231ccda31b1916ce29b874b2f0500765628b4319360074650448786fa0de464e4365813a5a72124d48b1835038646c8815002e0c34648409d8492096404e80970b6603841b28af91a7e2dccaf08d45070f0db44db4365849202742d980e10b0e025c1c380b706ca2bbca7f86fe86cb12e467c80d5019e0f9c2a2967f14f632c480886cb0c71092604e80e10b6609241b28487099a4b7c3774487a5be2be21b2d2df1a7d092604e85b301c209242ba8871099a161c04b8d35090d0926070809d15ea39c42c387e70aea0d94ae08a2f15ee2ad43e3824890e3161c04b88489047208c579484995e634ec6978b6c8fcb4b2c4f045b38b6612e404e82670d8a4ba4bc38705068207042f745b38b66027407086c31a4e29942ba80970b0e164c467883d101253fc3a4d48b156916ce04e86c30b661bbe04b80e116e62be47e18575116516ce04e8267012e03842c3857515de121c2ba8593119e20f470d855ba9fe202225dd48b1871122ea458c40890f53fc5b78ef91685068e3398b2681c3027496f80e081c70c3443840e19cba025c04e80e101c612e426084c3034633e42c380d51a6a59fc565848b0d520e0449640e38b1616cc071815b013a029c04b80b7090d0ece053857129fe56842ad8841107a22c446784790b2a19cc54940e38b660ecc070858b02b6025c5bf809d0ae2162c4b788cf107a22bc052958501c611e41978453263e1aa425d40e38cca25bc469882b119e20f42b8858b014a5614197931f0d52038c05d8bb70ac6535a2d9c3b301c215c404e85b314262c122d9c7c7012e162c5458a9906da161c2c988cf107a2d8412489d915121cc46eb87e10d52158c25dc0d5176d0926ad68125070a092471343b381c2025c2b883b30976029c37794ff2b42156c2c388410b66361225dc09701c20ecc3a484bb19c6262c5ac44bb812e231c4c58b7c87672a3c25d83b30b0e12943778b14876731641d98b0c89772a5c25d8a988e93038404b86a30ae2027405b87490fca029c3778fd30ce634d465c8d851df236023f2c7e50a7a387a3a4c097013a34d442487490b0e20f44d68b368977161c4c740e1813a038425d84c311b624e41338a650212259249cc3af15a5236e2618571013a34d449c8bac86ef03541f684b681c302741c9894b01c2162c0ad826712d503864a58097016e236c04e83930ae20ddc133836d2db20c140708a13094a275a509c5710b0e284a4ebc2671f39038644a8595119e234c41e882b16fe15c44ec80a52b0a5c6419880e116f6275c5a249d995123be454a494b812e236c2b8809d12963df44ec9753119e164c2ca8587075e379a4ecc09d1296299404b89d9167e373c49c8b6493b3299404b85710b0e164c467883d16c25c5c4ec4b61a9162a1a4a5c0970ae221242c384a512723464467883d129521262b88593119e20f4ad0874990925fec3a4484996c2212429e971717312d862b88a891df21f9246dcd3501390dde816853d11b60ddc5aa4b379736361a593c3572a4a0cdc47d4b238bd217b4c0d4ae5864a17ba541ca832d6d2a4e29e8d8293eb14f462649d9a916568459e49cb907a26b64679818933f522cad08b3e93070c648f149638cee36124a5d5992b422e7247dd5a1015659e2450c109210d1b8e0b8925f0121027645097c3013a025c4508b1b15465a74371902511f62f7c12c8bdb1306606247dc09d11422a8c3719025012e2c6c2c394fe914315d445048d7899a37b44f048a18dc60274b4e88a104b2349c57789db1a41228604e8211013a1b8c577809716ce5d844678c130b29208ea798b6c8dc75a7404b809d15de2d9c04b80b70dc52026a458b308dff025c5b346e3814609bc7ce462995ca20ea2dcc1250b710d9657a8e7115f2161c517963f0b2226b455a42f584de0c940f042d58d6245120b2d48b1745027604e81650982130c17a82d5129e2c3216ac2f502ca130c04e82d5129e2aaa16ac2f502ca130c04e969d05aa5cec4a78b1485ab0bd40b284c3097612e404e857107060d9457582d50dfe) (ReplayFast.packedGroup 6 0xef461c8d230572038217ac3591a3a076446788d9107a2054a4595c9066a311464e95af1a860bd45b98f99049a2f7a19ac35909810bd61b7858d1a4908e62ba82f5014e0cd411c8cce866b163c0ec88cf24ee20f4466927505ea029c19a880d19b2335ca36928b18e61c6c148871e8fdb1f0c1c1978311021d443aa87ec901b0e246e2836903b2233c41e88cd24ea15c42c695990e2251b46934711958a028c5a1457196e253cc57b43358b1e0764467883d119a49d417a80a70492522c6228c4328da302c19a871085eb029c2c7857105ea333c0ec88cd24ea029c69383650b16152c2998371014e51b4406874b2dd6492c3c083192e5a2f4a406c5330b0a029c64c8af5101a54045b742f58ae2076446688cf24ea20f493b82f519b2335466b96eb2b32555c5e080990cca36ec38fcb4f2bca2b5217ac1d911a2203c41b88cf24ee20f4466887524ea14cc38f8d431a8a5c4494580fd0e3638b464e81170e9e0c440a182e10f3e01ec0c9862105e91c7e93b883d28da1c7c93c96eb065e052c0a680fd013220c464d8bdd1306294457b483186924a2c332871b1c5a2ec46dd8b432bca2b1238fc3691a82295c64c45718e3e0764467883d091615c40ec88cd24ea49e419796eb119e20f429985850e92522c0a695011746026450e8b308e3f076446688cf24ea20f493b848b2916311462196eb06ce306ca45814d18862e8c04c95570cca3834388c8092bca1d222c7c365014e34720d3c103062a069a2c6c31d1aa915c6a458c4489db0c4c72744c38206069a20ec36b18a90986398959b063a1a2433e85c104c10aa62e087b685230dbc1c7831d04fa52dcbc982c12cde59b415485c10b1907662c28d9c81d30c6cb8140a79cba5a7420e81d901d20e5c14884c306ca162c3b3951b016e02e435485712b3e4b7c51987fd0e5e2c8c323981b0cca17ac2c785330e22029c7e28f8d1fae3ecc7e88f891f9a13b42fe80390f560fcc4788fa88e23130c7058b788b1f03a41cb841d14660d9414881d90ae21cbcc0d86650c8e172405c80b70f12130c5d38fc51fa23b5425083df1f7515c6261857101421614299858f119e20f4388871e883b0a440ec841d0a660d942c580b70a9602947e6471fae2e2df2388c4c329fd0a4e149847b82e207d4ab293a6883b0d942c58ba7016e582c2a58fcc83b35a7414880e9072e130c0ec8a4d264e568c30986690a660e5c1b2858b0a9648c420e847b0e3e3ab41f9921f0e2258dc9ba4711a2da213444f92cf0e221e0cb0a89dd0e1a0f6c99a92492402523c8434711a2da0b2ca15441d86d63154723880d10610766074963701d214e4074973b0ae20a443348533098616142c788d31056233c41e88cd10ea0d9405295852e325c5c197833101fa1c4420e87fd1122565405d93a706d609a4192817d03b122466c088c1197110761b5841c8e2315c43348533098616142c788cf107a5614198832f11225c5c1b588cd10ea31ac4608bd7182910760be83191fd10a4614885710e221614452429185225cac56b41d9ad4e0762148c8a901d215c41b288db15f616142998591119a21d45608ab105220dfcb1b8a9e8523045c20e829091b70d940748afb0a660dac2c588db2b46042474290870a961e8c30f86850fbd236e2b885330b0a16444679277107a5cec5c58abd13de2ae2454c8a915ad22f693b883d2d5522a66b988a8915f2ac418a8ada915303a41b28afb0a66162c3b381091d0a152c84341f383e652f23f6c7ff11791c461b28afa8dc305f472f458d9ade40ca260c53326550ecea5e831d0cb64bccb1e424d864609940d08a3f01963bac0f9824c81d303a4b4e42b98e6222a2074c0e906ca2c1426080b705720ecc25284c31f8a36dc2618571133e20f44678d8d0b2a14ec2708d0e8767163426183b316fd16362c6836904de5c9a2c6c4c30ae2267c41e88cf1b1a2e12260d121160a19a45f6972b0ae214cc26185850b1e233c41e88cd10ea296cac28891065e0cc44608c1684c71d6447c40e98b1a130413185330b0e15c42c888cf01d2130c38840e984c6130445785710b0e14cc2c888cd24ea51b4a7f8b45071214cc2b885870b22233493a946d29fe233c41e9585065e49e437087ed0e86539c07446e186da09bc4bc86e1169522be2b88587114b14cc2c888cf0e2320f431cd5a11521163626082630a66161c2b88591119e1634261883d1b66568454b458d84c615c42c385330b22233493a946d098216342c3898b29fe2df22c6c5710b22233c41e88a51c3e2d846c78a968983098c2b887110c72163426084c31b1a23344679275107a51b4a458acb1572260c457458d8c720e241b2858d03da1abc459c0d5139a56da2c6c2630e22161c29985710b1a233493a946d116632844da8bb29167098c3888639116603a62c385330ae21634467883d119a49d4ac29719133a0cbc07e927901d2312c4da8ba481d30c6413e8e3901d122ce2c385330ae21634466927528da3a2c4598e512e562aba459c25f0b0e14cc2b8858d119a49d44c18d751ca22aec46d88d4915f0e2455396eb11de2c2a31cc71104c622bc26084c30c722c32457c2630b0e14cc2b8858d119a49d4a3688cf0e220dac45788b304be2dd449c89f1129522ce2b888b3131632e44da8bba91672b2c4da8a9c915f22cc45748db8d522822459c25f06d6)) (q (ReplayFast.packedGroup 6 0x2334a7a886510f202ec11d47499b6e603211fcd310e9e327211ed24b23ae1e4c921416186ae2e02061c23d047e058406147318b021a6c969472596765794635471f8e96569a370c3712d111b0eaf28b7e8d2f079c69946838bde161c3f786a91722340a32fca371a0d18be2c097668c3f28dc68d45ef8a7636922d4c0810992268a2cbc57b302d163e7808f0508163bf22acc5590ae315c4811825e8ae3102420a84171e21156e792974908063c6a2acd8071e450f5e02583d68aaf04ac83e454b8bce2fda28ec0ef26c1059eb108167203e04cc75e450f8c26091a278c9dd26f508b6ba3822c8187017440080c28977221c7cc429f86c623ea017c103028200bc0b2429dad961c8a017c02f106507e61bc83570736221c081827503f107fe3a184ba83f321bc41e814b028e0a7414f855903f607e40ff447388e63dea277c6830d2a18ba261c69511c1130622f8a7a846f0c3411b44bb8a5a280a062c0c5104a16a211bc37d046d122e139962a81e3372c1b98763149a25d41a2848b264a03c43ef448b8ac21a146ee87d90c3e1c6220ed20b248e103c92743bf86b630cc44194ce877b0dc447a43b792ee12ca1d9d36f10a21ca42dd86350cfa1a24a60832b04de080c2e3861b13be167c85b4391871a068419185c118790d96346870686c3602433c43358af649aa18fc54709d6168217ac72d0b750b862bf9140857334e441d426389361472116c9110459097e8f9922b08223c92124c3730d2e296211cc4a304a9087ebe58de91b7d08468dc8fa908d6474a0d3d0f90696087a0cdc36f0dc10596261948a8293069ca4540a7803a5a72017c555102d0076113801d06e2029c2c785850a662bbca80972916cd007611381650042029c1b2858b029e14cc017801d02922bdc66b830d077e567c69e4149814e00840b282270b160d940a7802f003a15cc0ec88d9102a38a4667401d8a66161464d8c73158a15cc521835b119e236493b88151a3e5a4470c86650e3608e45d8814906521b0c00e825d1c69052663989c5193100be2c58365029e089c0b28021014e59540ec88cf11a220f44078249005e15c429c832504d205246a0402f8b160d940a780a7004205941138249022e1614299965503b2233445f82632a361d0c28684f109de143c1c58a27064e1e244688837119e49dc41e887506d20a2cacc97112aae4a2ca52802f01fa174c38d872504e60b144809285033604dc12f85390bde071c0d88a8f10460ae4776809b0421066e3a1814305c20b7c02c860906fe066a131c0a702ca089c2c58365029e0924b2a81d9119e49dc41e95992e224a2c07e871b04be098c1828311058a05f41d24263acaa0764467927725161c6caab85d30cca20f4b8880ff01fa56640178099022e23444078837119a21d429985850286584c1d28a8f10921d3c38e95d52a02026c03e866705c217f44b68c9284bf567c0104249acaa07644679277107a14cc2c28c9b158a5404acc97112aae4a2c4a88b4284731334acf8c96844f029c1b285750212089c0ec88cf107a12ea113cafb0cd2311c5d380b71ecd084633389a482cb0084053836502ca08443b385751a3a161411c82271a4508e666787c906e252f499383192b46197c3bb862f06c23de42f5963c842300843b380a706ca162c108854b021254c4843422bae7600820b2c1652d39089e29e83170aad0596b2a80a706ca02840ec88cf02ca0da413e8319294a34920b2c0212caa0d9405380a103b2233c93b883d0722522c62195992aae02643328165048a0dac18f8269118e08ac35e87710eee3fca0b2c83d02ca2cc4af28ab482cb0c7c20e414990e20522010c021014e349a010c1650042029c1b2825f03150386299858707021d6411c85552b4d008613180210a66059411380e1014e0e3c124837104fa0c746678575202638f47074249814e15d42c381d9119e236441e88150492322c1be8c3f06b224d43a4402182ca029c2ba81d9119a49d46918021199d098e0b282270b0e038405383651a5633442ba837d06b20ef47028a251a5a30ec5ea95b706e209f418e901282cb0d9405381651a3a097e2ba81d9119a49d4a368c9082cb163c11380e106da1f1c2c380a704be098c190857503b223344679275107a282c0b28d950e620eccacd41658aea05943a489b1099a156a131c575014e097c299858704c65cac577950116cd0ae655195011635098e0ec88cd24ea282c467883d02ca122c46a86a901aa207a12fc5751b1a233c41e948b187e097c6ca882284bf363446692750b0e212469d89832dd62f62113d65506ca029c07080a103b2233493a946d119e14cc1138d2504be31cc1db8c9684bf49dc41e825f141627841db824917822d3c13e929706de013445e425f99a60d64995422786ca029c07080a103b2233493a946d119e49dc41e82271936325cacc88c52aae282c04c8b430cca38345d84227814e03841b280a103b2233c41e88cd24ea089c69e948b0ae2282c621898317b9089e1c480a703b2233c93b88cd24ea098c50589e1044e097c1b4858c84bf49dc053826313c220f4404836b02ca097c957422783b2233c6c781d9119e20f446692750a66161c24588092b822e8c12f822684c720f4411948b06d6295c61f4239a8da045c13140e18aea0d94053823905ea34740ec8d27119e20f42cb80fd2916) (q (ReplayFast.packedGroup 6 0x14cc8d040e58a92397404e8c1d0656107c149838908aa14ec2638595119a49d428680811df603948d080bb04f6055c3db937500d22ee22a4ce5d013a3074195841f052600842c58549070a1ef433a8533029e2e449c28e028ceb0e2473c91d7075a15440a890e7025a22821c2c58b0a5a15142ba814f03b223344679275107a49dc28683850706385cbc18a0b0d661d4435a810518cd152672e809d183a0cac20f829300420e2401a84550a76131c2ca88cd24ea143404080e501760eb42a887b70f7a09ee38d84550a76131c2ca88cf24ee00842c58549251609ec637455182ae3214309933110b9107e04e82931cba30741c4832b0c420084230865108aa14ecc0e84c70b2a23344699275115620442868081083e15440ea81cf03865b6419f82fb22fe453c8d5867505a21b9c6084675a2fe44448a789a323560b440fd8b2a8aa31e247978f3f0f5a042479e8ecf0e12503c40383ca88ab15d422a450d957e282c55c44c7898e132455c4455986e2acc4ed8c308763287c09b813120550e1622a8b3e8527397404e8c1d1322397404e8c1d0526604401042939cba027460e832b013a397460e802109ba09bc32687070e0a199434586a91c0614b42ba8e17160a2cfcac88c6e830b076c51d819082e33b8c784812d1d9d05b6048897c813b0274b95969c81db045c3a7850c813b5a7419280ed01721b1cad1969d2b3e11ec1b48171052602743b7894d030a0ec40b695a30e862a44581836303ce1f045808ac715fe0dfc18889e11216245438d95d082db03b4b4e816d02e302e436383690f9209f41c287472e7e05c40fa93a700124cd20b6d69d014e03b41b480b90d8e568c23d87fd05261dbc0b683b18a5a5adc1f384d9079a1924224416d814e2534acf816d076216541dac4cd1ab50ec6467883d2a062df20b6c76f030a029c1cb83690762568c3a1959f0b1619ec0b683b500f615442f78595099a2de468189ff2e7915462c588cd119e21d441e94a52a0609cc13f8675168905b60ea86490bc61544797913b240202040b6467b88c2162c33d8683107a211446789210bde16549459557099a1c6c33295e31a291a0ea818b7a8cf7075432485e30aa23cbc89d920101024b1caf08d148ceb0dfc18882df23ae043c2a880870eb511ee1b483970f9209643b387fd017228cc363847b0c8e4e1c0c283b525ee5b9401e8a768527184c1cb82928c831bfc63b461f8e9e2b42298c5310e3d16e61c185752b4e52ac3a887550d6604122d4c31b05f915763a585752f0513ce3a58759159911662b5845886931d3c660423b8a6615720b1c0810992039a076c0ed004104162c385750b22233c41e95012e2e161c2ba8591119e49dca5587c306ce0d243e98163115903b672e823b020a03b427985a906e216e43348afb17121f8c0f386651a6516e608284f32b66233c41e85b92a062c122dcc73116fd16a60508b051ac61576ad988cf107a1b0c6728269064a3f3a22ac4552a06278458744f38b1614cc0a785810b5103b62ba838301da13cc2c085a929565e0c35885b90e96157471d8d588b7319a45c144f38706161c2ba80a10a6652acbc185910d621d2c3ac88cf19be0da46ad8d590b1a3282076c3830b0e15d4076858109e616a6bb3960a820b025c2d4810516fe16042dc8b050b02025c22b86972a06199441e88cf0b2a17bc25c84cd1a2e510cbc797591b6116e65828d470d2e1994c0a45a9812e04145bf81051ac63574af08b04820b025c2ba81050abb2de44ed8a90820b0e0c2c38575020a13cea8094ab0d622bfa082c1050b0e53fc25c84f2820b079c2c3918715fe36c4358810489e714b41c185870aea276ca818629088109ee04b85751606276c5ca83830aea540c4ed883b107a49d4467868284771b842ba8e5d047609ec05084f31ac60d9c29995b3119e20f493b95990faa0264332969b16fd13ce1c187c30dae11842ba80a109e60d9c29995b329565e0c1a488cf0d661ad43a8867a89e702841c184dd0aea14cca5597830e861d2c3ac86a929ea3dbc06984f31abe2664135870089e72d5c5cc8b4d064e0544819427b8dc202842c2827b0a661d4a22ac585162a14cca80427b8dc203b6050827b0a660e0c3e181e706c615d4ad994ab2f060d2446688cf11b21acc3ac867510f220f40b187ed01da052a13dc0a10b0a5e8ca808b028477397404b823b0f1209ec44a8b7f0aea5e0ca848743168a16e45a8427b9cba08ec37084dd08c209ec6b1809709ba339458286c307120da4051883d119e17bc6848db117220f9c05d86e30d761afcb76961900f619043c7427b83ce0d8c3c484fd0aea1f0c2c383830e9252acbc195090b221acc3a288cd119e21e441e814d0296027c07f87ff04f611542798fee847708ec6b0809716fe28dc6f38a470dc21dc42ae85a9160a079c1b195030146597441d8841107a1c6c43088cf03fa17bc0b78ccd191e0da419396608b532c5430f80a30b511dc66f38753aa022c1211dc09709ba0e0c11d8b7b0b0e1d24a808b008e93161c2968e6b2d6e18a4a81423b812e1b842308a47146e08ec3b88b4506ce0e0c2c387c30dae15d43a494ab2f0616441a486b30d6a1d4c467867ba4ee058c3e985d30cf51dc66db8b56847728dc523858704761d24a808ac68477161c51b81e706c60e0c3e185750e9252acbc185910d52) (ReplayFast.packedGroup 6 0x320a314c57502c6161c00e85ef9caa164226cc4d902c6007434185750b0e56c4299852d0bde0e0c4ed85931a06352425c862917151a0e72a801c89b3096401081630706161c00e845709b213742ba863915f62e2c41d883d24ea233c3f785910d525bd48c344d982c600745c5883b24ea282c57f41638cf6007426c87cf04b218e433480a116fe2e2cb1f95e1014621046b08d5d10560ebc0b18d0889b35a7412c802109b260446b144d98cf60964010801d0516040c0848683119e1a5c12c8595210213646f346b384b2351c2ca8697899a3572341c83d171519ee12c8b048ceb09645f5466b8a5a2a0a320c36f02fa1b3c34397308c7b03cc085462f86f6596212cd69d25be09644a680a684b35cec00e862f0c7a18e433480a104b22e2cb1f88451242356426688c5112a373a31ec62f003a5cec31c80a104b22e2c41e88cf1ab61334c0c8d5e8c73041c00e462f803a18bc12c8107014118be581973b003a041c334862f171658fc4228a9512422782317d63f1615187e26e86c1273a1d8cba7875d09210aa619182a88c0f1b14ae5430b8616206a2e9d7f5280116e630f8b128187190c06145b3820630722aec55d19e21d3c63f437f8c0e2f141bf8c7e8b0b4cec14343cb8eb20f2a076c53701d915c63f38640845b4f0411643af946e0eba2aec4fd0dfd154629685708427013410943918b5e0e421d9d49b07650dde3688376823f0e3c08f454fad6e5ad22a4c56317f515163e38a4482d71f2c0b5453d8de644ca29ccc4f14be312a298c6711a890c2e26e830a8a1b48cc8f984711f7d139e0558a88898f3f9c5f093aa89876004639447b969e19bc5ab4455894a2be220fc4cd0aea27ca1e5cd8b28d905867cc955502c10e267398b7285774ff430b84ae845f0aec11743858c722bba1b4c0a50e210c9e0158178863316ac2d684c285ab3c842848f3e843f5f2c10f8de913763782149d23121ca141490b427b8802486213bc4e7232509b63d682c484d3494c911850921d508ee01f973282e30ec40b8422b86960d04bc9422783065b3a0a7d69d0516053c00e41d98c7a14920a7c36915c905362d785ab0f0d04167378ede81cb1f24a0840c38d161c1a054d11f048d027626e8f7a812f6044115401d813a2e9405480e5013a030c0108aa5003a18bc1938369020a025c4f3853303b2233c5f48269108504165f48be52bc22c72061c09d01ca02a400e853908f6007600e8021003a053c1138105154a089c0ec8be70cd2233c41e88cd24ea0da42ba80c304fa0c64a528beb24f20cbc0a5814d17d203f404c85810d365a547f440c381862faa082c1051549089e29e853317e107662ca84cd1b1a2fba0a7caa50e4e025c082c1050b0e300459484cd2a06211460288d93031007600e858b129a089c0a7823b04da15cc65581d884db25345f4423b8b16053c11d8aa715522aac54285750fca5f6a11dc58b029e14cc2c28104844f025c3938aa5044e08ce2668be4844f1654467883d2a062c72072d59f013a39740548ba5004260445f485730b166044113814f1b6e076446780e50d2609b4bff831911e6030c11d40e58ae607644679277107a14cc2c29711251603f438d8e2d11e6540407242279b6e025c3938aa517d6161c082d501163903965948b25196a2c5a061c0e1176502a604e8e5d1785027e0d48482813b027455b809f013a039433480970b16029c299969d14d2041429c80c318ce133413480a8818719a40538d8d11a620444679277107a118429980970b165c44acc95572516040407f809b0cca174c6258c4d1352133411986670e3a230c1348c5d25fa201435e866b079601f497c96071de102a68d0854f2335027e04e8ab7014e027404f80e52d3a25340828b33018627d405440c398ce0a4c63540a991ae312a04fc0e5013a397413d8a870aea2ac411381e706c609643b3894d15f62abc05c8abd1b1a0dfc35487c1119a233c4348865107a09dcc02809f0152030a13dc09d1cba0394082858b044e09ec2c2853305aa0e144a68202870b15cc0ec88cf107a579459942d5aa022cb213dc27b129a396c60f427b829e09645968c232bc2309a082d59f01cb027472e80e5020a19a413d8abf0aea16cc55d427b8cd20b546288383185e09ec63242d58cd231441c182d50dae008429998110aba16e463542d5984a09ee2ba8530820b039404e810504f631b455f8c69167e0a4e26689cb2a0509ee1c1827b0aea2ae416a8aba84f7161c6178c651a5e2ce2082c0e5013a3974082802104f66044558427b804260446148c250e162cb2082cab718a227d41c185870dae080c2b985911c2e233c35a86b3107a04143924203aa022cf2082d5a70e8a0412072c09d052603941018a690041080e4f3853304062afc2ba86d51571080e299827b099a080a13dcc690b72319a101c575189626d462840e59cba027460e829301ca0db4010800d0b0218ec2db87c70712115c101856d08aa13641f495730dc60d4407c873709f615148084203813a0a4c72e8c1d071203941b687c7001a160422b85b70ada18ec04e84c70a76165446688d124ea20dc28682030176055c13d810f060a5ec213dc1570aa24d6c3de42038a76131c2ca88cd24ea440c28640e59cba027460e832b083e0a4c1c4858b0a925b6419f80e5070a1ef43df820326ea055cac68a21029e)))) (q (q (ReplayFast.packedGroup 6 0x1f3e7418adb061a2b32261c0df104e20f42618b5506b20c3464c867b1905130e18b831109851f361d2831706220da45604777816e08445778b6701463ea20b5c5930afe0d443bb87cd0f9e1f7c27184af0fc24b440b587e88fbf164c2bf895d28391f6605b810912f60cb48248f8f1d0a1f4e05295308f9f164c2bf87e125a205ac6a547cd8b2615fc6bb47778b2615fc4ae85430ea21f84968872f0eee080c3b48df50f83054472247778b26150cac78cb1175e1a843f489532ebe05449f58288860f20dc44483068cf75614052867a8ee318e42a840cf8726033c53d40c786ae031c1cf476f991232043fd8ac28ed73e5c7ca840f1f211d8e0528cce8ebb3d647af83f708123d6c2518f5c8eab0d647198e18844b464c91581d51e45069e1b78229034e08923a9c31b19290ae618482750572522a3a8c5431be51d261b795ef197e1c6c8924745a1d63cdc095908e8e6343147008f008e3f1d1439846998d321c7a3a2c7451d66106480a4745882e105475a47319d62403c20d900c8e4f1c741ff8f2c8e4b18042fd924e8e3f0f349cd471d8ab609ec20a83fd1e3d09ee20c841704f5156e2ad97490836101490946b78d6e211a372c96123890eee3728e07134e0eea388c3ef07d61532385c5e92b011c067608ec508163b2237fd1b5239a11ac7d346f3a5525aea373cd1d19221d6469346e59c0e1b9420683f51e3d1b96788840123d51b5692a924f0dbe48ea367c21b1c110e76a5a83d52766292a119c46f08d23ec200bc57b06fa005cbd388870e3649dc11987be82cb0df41ce402f805e154c0b246c789ee042a148c57f14c1027e4298b8f0045003e18d827d071e0dbc148966f2cda1cac2e0809f001d1b0e8d292d923451b0636098211ded1b066f58411080a460235eccaf0d7a463420d918e8d7b1014203919c8ae315c42ae8ce88d735d1c7bf46b5862e223a359c24306a11a06ad1875d0172184c43586808d2f039c93181468d0713146bd467ba4c6272233ac4db0afa1daca1a466b9ec63e9c09d8fc88cd315f47bd4661a1c2472c096907a8cbf423c875858b825a47722acd0911af2477a2a7d09321de04b48f041058a9e041409e813b1d75153e76b90c70272408229dc07b0b3e376c4d74531a2ca42d4284917287130e2429d86730a6114ee4b18d3e8a6713a438340ad869a013415f405780ae009a053c0ad062e0c54053854e815b1564189853b015a14cc18b858a8c8b178c2f4870682db58740b681dc8c7302b40704629867e5bca2cac40d0b2917be81d89e88b531f1c1b894bd071e27b4a60857f04fa16f42da865b0cc21df4bf693170b510036006895e8b7300345154595801a556a2c9c00d2a3d16460068ac889a30034268458b801a2b622c3c00d15e1135e00684d689ab003426a4581801a321a2bac00d1a0115ce0068d0a8ab300346754551801a31222a7c00d184114ee0068c5e8a7300345b544cf801a133a299c00d160d147e0068bf889e700346a844dd801a2c2226cc00d1a2513360068cf689930d8c49944439e56474c220c1d12335107e03b806908990ed688b8ff722290e368fe956922690e1e67f8cc3185629f467e4383a0d60dde83d83f920e50dae921920107f2487a141d03d20e24204b29909080e30df403842018e9a189c10042678bbe4c2a12fc7cb0f9a091a12cc645072e28ca119c8192f8a5a8a101c57f0dc906b603683f0835712a495441638ab215440b1825f081a47f20b1c4192fb1053e0068cdc81c3003457e40bd801a02f2056c00d0fd5029e00689d4812f09c48d4402189e616e200ec6710cde2d3a006c14f003a096404b800d003a029c2c380210f9e15cc55b8c4b015a14e42668233166500860538587001a008455b8c4b12b22ccc2998668815b2adc60e841f18950086053969d04b200842c3800d003a0354adb80ad0cd2038469a8db1006a058c28f94110b0206aa0b1c2590042115c2ba800d2dee12c435484b91bae3032070cafb2a022cd2056c2590042161c006801d09fa038405681630357080c55e416389fa058a056c0d51166283c52e80ad1829058e1b685810f8e115cadb8107a62e1f82053c00d04b23142006c0a702c606ac00681ad014e041c29980a10aea161c00e8b8b107a233c2c984cd2f121102119c9250b25041e00681ab020e06b405382330aea161c00e85330cd20a0c5c58a7d107a211446789210b26555c25c8665230e192c56b82670e0d0a0e5c588451242555c548867115fd08ce2c38b030a660284119853b0cbd08ce2ba8b8b107a233c1da8592835b06ac00680a70a66028400e82592f12379a0d5d69d020e0e1c00e4107801a14cc0539609003a162cbc4854e815b07b41b59267035a1a1c51a80ac801b08cc00680a7003a0964582810701422e2c41e88cf0b2a1324bc48d08815b0e340f6836b1c1a0d4405780ad05061a7c0d58022801b0034119c5870aea17ba006c0a7003a0964083969d30222e2c41e88cf0b2a115c33d86b3099a00341bb8d6c82c759d400e4097acea008200ec383003a058c31c969d012e02842ba86750b0e2e2cae0883d119e16445f383af0885058e0b1858709b200742ba8e55070608cc2c944d9954a0e0eb4e84d9012e096401084dd02c60e0c2c387c3003a18a429685330a7619a40508b8b06be20ec93a866b13f62d7448681e70d72) (q (ReplayFast.packedGroup 6 0x55c06980cd2b6e056404b834f0696257427e859d09be138c2cf85291bfe047c0fb81f1040e1f84968810d10f6226410785f50ed21834a83828b004a08d48888173108e4d149a49190840f025c2c9895d02b256dc0ab80cd01a602e42ce84df09c6167c1a78dff023e07c4294834b05060824105820700a24c646d081d303aa529caa5405183ee009427e82a3248a439c923913b243e490c2fb85d72686018c02842a38b2602e40ab80bb2b6e257415182850a7e0aac6ac8b011abe34dc69142ab8a5237d43d282b318ae042416f87e505550b7e09d87348557418c09a9026854714a42c980b902ae02ecadb895d0546012c02082850e8a106c2018f20854717cc3af82850a7e10746ac8d610d622f9a142cd091a0e2f1c5708cf50666340a141d1a1217e38dc09989091df508d635e803d046a46746f7918c846b08d409790530806413211ad0b9080642f2115d401213505b6550823515d9047e294834b04e207d42d685b50cb60f4c968828527d605b4866811f1b4228ea08fc0b7069608ac0848167023e0a0c1448f691f1e04b43ae4289814a094c3b18d2514fa349a142c0b725ae194c8d18f9d234246a43cb83a482db09c429487a50f5205b4141816706520422141c0b7047600f41c38955023e08360528f5482db02dc35e876b047600f408f80a52a62416208fca8f1d0a415204bc593012e15a42b597dd096e167c51440d187f241b204bc0d106a209cc2c9895d02b2025c2a185410b3e166c25a84af24be02e406680d301aa05442b38a190e861c5408f82e72b1a0cb43bf914b28d6263415182a50c1a0f4c0b681d12dbe1c14351820c82db0c1405d83bb009e05b404c80b7043a07dca438283050a2bac5738ad315be2ab400a4285850a332c6638bbf199a0ccc6614285b0121dbc1ac839f110a222c43a882b05be04ac06f411f86a2164c04b859f096a05442cd84af0ace286438a80d501a6033405c85410a860564068811f297a2634ac6877f28d61834155411f8e2a12d406a80d30172164c4ae84fd0212047c6bf958d12f61dfc8a5800b08ee18341e980891b820eec769895520ba3d5c831948120b5047e0848715096a034c92f859312ba13f4165811f0ef60bc4123828905c212746168109093e0a145fa867b18360c5c620449f87be384a170c6a7021208bc170849f01020f7c780905f239e010401f829b0c86170a24fc10912aa4174336904087bf12fc040953120ba3afc1fa804120b50b8635381091d0a398c83242898212153c0b88e13280201041448c4b1a4208bc10842898dba1b6c32f85df0ab1025e1a882e102a2589c29488030e2a025c144810927121f7a117c31506263382116d0e71cfa421a04bc2e102a2164cb13859d1bfe00941a885290e2a127c27184df01720354069815901a2257427e94bd219a08bc11683df06521c543bf914b1f0618341e9809687bf08b4155828b004a14a427e860d04fe060c11386631da61a8c0fb82a707ca227c97d817307be148c84e81331dc9148e09a813d1da10f7e851911702623b9a153c2a721b246f40988f1c854f0a9c86181331dfd0a9e09a813d1db508b629485f50efe08b43d482a70c02180c8589161026a454a153c2a70c1242cc8ac813522d50a9e90e90db026a470a117c22f054e1f7a1bbc5f70bf617f48b142e18b260564068835112ba13f4ad684b7096a59340ab845f08ba4ff426f84e3023a048c0118dc70e2a02e401281d90b0609fc2fa85ab1f061da430683d3012e59ac155c22724f9025e15182a5054e025c0e8899305562414843913b2ad64922155c99305560b8484781391e6d0b862f887970b9a0f7c8f742aba12a04e479e40978b62025c8c491a10be2468a13fc77f048e315c323822d86521efa0ecd5ad04b6095cb1a97450c3606e43518183037a1d7c62b97ab0be503462c9857f01a2035412d84b7096a593422e859f0a46186c086416b95d233ec66487fb1a2903461a8816b04fe5864a5e8593298223d40ac857f12ba13f40ec81f7293608b425a84af24be033406981510e6e159c0689627004a2864148971b05c21504ba289b9045e0a9c4d085f505561f3c48b86b70cc20ddc34246b7897e132c6904685a0d604b4868437787f2102c1bb812d21ad0aae15591c70d0a46bc8db91131cb24542342c3f92692227c97d88dd22450aae8e590c9237e46cc8ab911907ea1adcab4422d8b2605ac0ec81f72c3252f4a60828b02b215fc1a8895d09fa167c26f829125a25c6c116822f054e0aac6ee86850bea1f8c25b964d02ae117c9fe85830b7e26e4012879b0fda1fbc8df91b323b6455c3f390048fdf471c2019349113e4bec46e8feb21ee246c88e47eda3aa1fb48de479b8f360e3490f87ed8fd63fc4804901921fd1fae02f83e5113e229c97d885b11ba43f4a149138871b405490c838d00be01423cdc13b0f36422c7f0906f208a41dc3f3c3f712351e6e09d879b11c61f96201840f20d11f8e0a887df8fbe1f8c09a813b20551f8e4f590868fbf475c3bbd0670e6b04bc86741d9a97a164ca6088f50afe25743bb87df0b3e0a449688735175e1a840ec815112a51f7e2c9857f12ba12d4257925f02a2159c50c92d122961a823bbc59312ba02dc1a8827f297a53040ac857f09c6168425a829125a2150405d8737045e0a9c1559747009e01ec3bb87cd0986) (ReplayFast.packedGroup 6 0x1a8cb19810d021e04940a88e450232048c138816d128605ac01f946b0f425b520b6d80906a60c14157839b111220dc0b6804f26321af40d3416d860a01ec02081d702860ca411a81a682d70b1401f89428247096c12b81d9037206ec38697ab2ed1046604b859300c6167c086815106822574271815909be001c484804b0232096c12b81bd041d046613886c1034d04362c9895d00c6138c0ac80b90b3e137c00395b702ae09c405d8e371212012c360828481d7164c031859f09c6056404b8341067e0dc4357810901d6025c1a1806306e20cfc1a086af021a164c4ae80b7021202e42cf859d09c6137c0ac8353021e04940a884b71c8a11743af872f141a061c3df87dd060a5d1ca70804f04e2602403d839b111220dc09f89551d0a1f4c3b5410d8b26257408480b90b3e1674271815901d604940a884b71c8a11748a582790d421f72075d5b704e238da074cf951eaa04bc7b440638b26056404b834312ba13f425a9667095e02ec06a81510ace589c50c80b90a5a150c3a180e9021a048c872923b242e018c30083e511460b24075836f016e3f141d2831723a60ac4840812b102503ae87281092102384c075832d05960462091c12302d60dbc08486a71cee16cc83f416b816e1d8c7e2412386820cfc1b886af021202dc3b185b31eb90436091837102123a1484040e9896a054404b83432cce12bc2b38a190e86164cb1385410a8614b405c80d502b22574074810d02472c0408fcad706a60c5c556839f110e222441e880f0f3a398c1b78384821b0d041a9833f06e21abc0848e85021a2acc5698adf2a9e08bc5568948821b043467083a515762ab41aa410d95ae0c5c556907907fe39d2074c4b502a2025c2c996270a82150c29680b901aa05641a08353067e257407483710d5e043425f811f199e0c5c50a95310a15047e67083a5188228541aa410d8212255405b8f67014a33d2074c593096a0544b1385410a8602e404b83432cce12bc2b38a1901aa02ec92f815912ba04343bd8773048e047c074816b02460dbc08486a712aa250484a412386ea02dc13886a3031e3e748d29111014a251a074c593096a0544b138543017205642a0811f012e0d0cb3384af0ace28644ae925f017604343bd8773048e13f436b86430dfa1c14ba3868d0bd60dd405b80e9063606ec091816d1dc63c847748f3700c61c942f7416d826203747ba4123a19e471c8dc8fa922463c240318026823f12d40a880970686599c25785671432164c4ae815924be02ec05c96270a861504086877b0ee6091c35b86430dfa1c14ba3868d07760dd40dd80e8821b452c086836f016e1a9409186fd0e06074c08f89170f9a020426141238d6e069a08fd14b07a6047c04086b70dfa1c0c0ea94ef1df9047e1088cf4821b0424196897b07be255483340978172043404b834f0b26150c08f820b2c8605b47228cb12c9a20b425b845d048e191c22f8a7b004a1524229815909c6137c25c8123024a0d2c4ae821f0476061c12083050f4a0a241518aff05563482151c2a315de15e416f8ab118e22afa16fc57929162114581892114c50a8e1518387055715e40529719108222c423a8479078619942f942a381a202040208ece851354c47428283014a16cc08183bf189d0a0e0818c4a848b3ce436c8f3a848332c441682470c8e13f43df82b30fd20904a00824503ee4bb42c181a701a254c41418289027647647d24289a43245a4304838c85070ddc141828907f21fac80442899f6e486c23891e885070ddc09d87ee81a303448349077081e41d2122c24512aa0e1c7b380a52a9d0916122828915de02ac54842458cd6090c081824481a3034484183f720dd034620180d084873d847af84031eb509060ef81e304824dd211dc18f1c29087e32389090096083e10f81a68417054408f410d823e054425b845f14f6049404b834f0b2605b42cf859d1c8a452c22e815909c6137c1a5895d07a6082c3f092d1021a226435086f50c3628241079001229e464448d91a6846b14fc6918b01014a1daa107c87306d614fc5f3420b824a452c1e9812328d61a740d39007288a500411d832d12f63ea483391b923be11c4a9841a795c233d46818d371a0d05b6540811f812e0d3c1a5859312ba0564adb815701a602e408f9667095e589c37185670a86150450c816d263218342a48da1034e194c2f2914b04162f244b990572d860804104420b837a074c17c41a7834e09ac38142018a7626bc6ef8f18834f368430685410a860d2c33282431fea17143b99319034e245c100821103ae2d245698aeb155a19e2100ccc306c233f20d3d3190a76069c5778b491212075c044823b1c2625ec1ef41a7834e1f3c10881d71df5069e5a484bf1212075c709416d82da1bf4121870482db0d3cb3384af0ace28642c996270a82150cadb86e324be02e4069815912ba05b41ea97470082069c57f8d210402020435b8f2a82db05b410581a715fe348410086b71ba508066638be31795069e36a8e8f0db61b74926416d8a5a069c3f092d1021a1c6c7fa861b0ef61d0c05d8bb9060a08040b58d0302da1cec48795968403466c35b8aff097a2bd45628af904022a8a0d3c1a702121a9c8cd82090d6e2bfc7318b011d0a189c84642098212255482c41a782fa081ca008909034d081e0ee81e305da563208fc5930172))) (q (ReplayFast.packedGroup 6 0x3442c941af82061542068c57f2b1e034437487ad1e85034636280d081ef03dc83b83f520dd03de1ff81ae81a303dc7a186890cfa0aa42bf87e1067a151c0d297470dda5304084885101a21d44a4d81b304160eec4aa820f0436185c7a2421b83ba06444ee901e841f320c08b818a841701e4a2e81dd000e06420d9c0f71e861a2433e82a9034a1bb433294c110a214b4068875129361aa403d9035030a0c144c281b318ea32445a2801b176508065cf8b2b1816006c60441b38366307461c8b3300362e920d9c275036633945bb8cda8367040c1838144835f102c834418f88e211bc835417389c6164a068c0d101ef1ca4397878e81d703aca9740d18dd6033ec0d8f4302b5031e00a8ade817b5a1c67a40af9c4a2d6a04bc72f1e8501d67bd80af0739000e0df80bd038229bc001400d86fa031a001c593037e070400680bd02c60bac03a818f03664bbc11881b901aa056452a871f01ee3a740678003004a012c41092fb0d725d1ca2680d10ea20ca4742809681a30cb4068828b2cc605cc88440f794aa4f02006c18f03720bac03a92ef037e0034182859314aa080407b81af158636b4640420182b203547818ad2835f0bac00681bf00ea4bbc0dc815914aa08040d78193021e0c144ca83810f8603541ac835d04e62b8401a8e9d14ce02dc94a8c2a8403323c6668aed1f2633fa0ecc9552e2230d20c7c0bd0c3a186c15d40f786f20df4647400d85d61ff40df80bd038229bc0e080bd03b203dc0c78151036606e4145800d0402092c05c4201a4e216842be8ae1016e3a720ecc1670a424c6a0c7c0bd02a203dc0d981b9072a1f240c782a504961fda0c7c395196e063c2f396c325d5063e3ba95a281ef03dc175838b2c1a1f241d594e50ff2093c125885c81ef02f41758e5b065902f6175818f25ba4b7c05e8df3031e06e403a81bf038201e422880bd03b206cc17580a101ee29ccad5812913ba126423b937327063a74114814d151e1ed4010925881ef063c0df81c100f211440ec82eb25ba06e430e80750bd2168c094849901ee06bc08c90fa83b301e417592dd0372070430340bd85d6064c18280bd15f6043c26e83cb0b21063e0e082eb0326043c182818f037e113c0ec82eb25be1ff20ecc201038206fc227818f05d6064c18281d91be602820ecc10f03b108062b98581079613620eccd090796320a0c7c1c1037e059a0c6cb21091623020c3c1ed06de05f412e82490f0a5cc20bfc7090caa1d5c4c0410d814a043429c416d8146079c491416b90a6359401141678ab61c7413d87271e39048e3a58348823f16bc4ad41198afa5042086c0a30156161a07dc1f701461152075c1f70146553a074c03308d6103406e84d281a7034c09c812f1d2d034e7a781331d29034629f8b00812f2a3c83e8ecb1ec65ed484240638c0650a2028c59300a2018c25a81530b3e353a031c15500a3164c4ae8097067e014406880cd01a6035439b80630b7e13dc292852b02b24fbc05c852d0a8615042cf93230e860424158808906e203a410080eb179a33ec5f18ae881d7047c18b94d281d333142cf820081a3014426084b680c7033407d873680a3025c1a18341067e164c4ae815900c6137c271859d0b3e063c07580e906de0dcc06880510b5a11743318a6d0d9e088c08687a903b1034608486a71cee425492489550a7e3382028c593012e03a408c834300c6063c0038009067e25743b4876d0ebe4bbc0c6864700a22ea410c81dc80a3025c1a18063031e1d7c32380e9031a1db400381190ed24bbc2c9836f02120dcc07580b90b3e138c26f84b902b22574086821b00a2054425b81a708a60a24068824300820acc0ef830505462bfc0528d20821b1ae4084812315a62554acb8f5481d3046407580970686018c0c785930172167c2ce84e309be05641a0895d016e09c407483750d460434b198125034e059c658876904fd059e670853f234103a62c9815906a625741b8810902d6054410580e902ce01040eb81232b2e2b4a0b5c1090b262574ad684b70fb211743af872f141a061c3ee9747009e01ec0918ad319861a0c6634123821203443b587631d09046604b834300c6063c2c9859d09be0d044ae80d504b6095cb1a84b70c3606c40dd80b708ba04641b88109009e5d1c15987dc8233035425b845d00c6164c4ae80970686063cb1a80b70172138c0ac834106ea046409140eb8b2603ac031859f09c6137c4ae816d02fe07640b5420ba15e05a60b4901f026a41220ecca23034d05ae0bf8593012e05ac1b7810901d6018c2cf84e30416076471b420b8b260564084895d024a05444bd84b720ce114c14441d982d6025c19f821306de04240bf817103aa082a0bfc593012e05ac1b781090686018c0c7859f02b2076495c817f0416074c71b41d9860a05b42c9809702d60dbc075834300c6063c2cf84e309be12e43d4817f03b2082e0b580eb0b26018c2cf84e309be025c1a0820b2c660142105c36f0212086c71b41d98eda164c0848743017205644ae810f02a212dc229845d05121d7c1518c4b090232820c7c5930b3e16743e0852882db03ac04b816b06de164c031859f0d4e32c439f85ed0bc206341a08d7d2c66042427184df02b225740288151096e069c229828901a105ae075859300c602e42cf859d09c6137c0ac809706860d044ae80b706ea) (q (ReplayFast.packedGroup 6 0x3ea000c3ff000105ae1c7816a85d716a431c409f871e027a170c3ff07890b7e016859480c7017403142678dd2099a169d80906fd0b362de8390815b0d0c0564291852218e2164c3bd0c71092e12597ec8577530431c41f9861a07e2159c25f10c50abe12f889c831f41f40c78f5c8557178c1eb42a9827614ba151c409015d09361268730853f137c9948a7284eb09d42a384df0a3a114213ac0ef2ac1020604080ae840b028c0528b1a824f259c3b9933b040a116c093425789f2212a082c27504ae041207dc0fb16e50a362cd81aa8513069c2568704850b06ac1f84201a00608047578f4684ff22bc1898317157509ee032953284f314dc18b814284eb04144e0812f02663afa126c24d027a437a0b1c16308a202ba130c4bd015d095e096813502623b1a127c46f2ce105b6057816d26d63842126cf23026a3b72125c57f0c71020e01685cf0826505404142498bd24d3a000c4cf0b7222dc00095408477040c59942358c8a0f6a117c53719c100860108afa841f1a2c248825f19650826ab289dd0161080606d80d91d3d059e2278167015d076637f8f9f08d23e8a0d3c44d077602ba075c9c31cad031e19681da817b4b4c08440af817a02bc66240bd82b215d2057c0af1a1203ac68380bd06f60d641d088870aea273c06380eb0dae069a075c5750afe02fc2ba80c701d61b5c1cc827103b234141cb95a301720ef418b917f065a4ae416582ed274e453c256942b23210766a608208817b03ac55080c703b22f3c1ad80bd110e49dc41e88c52b325c44bde928b2aae2c6404c80fd127e2e820ecc39701d615d42bf80bf077a2c644fb8ba0818f340c0ec80c7045e08042ba41d99a0608bc2ba81d9041d08be570822f190603ac11a823b17c65ac45e5423b81d602bc5f18bd0846b08bc64180af19fe5ac4690422f815e0d641bc81d91a0a0c3c1cd8887107a5a1c67f959f1a41076607580c70ece320c947835903b20c34570968d19e90766063861f1a050696ae18337053d03ae96f80c7815e342205ed5c90746320c18b87671a0902be07581a5017a0df42ba857b24d6031c58c930f17c602ba063c0bd034a03ac1be857b24d6031c5af967514ce2d6a075c0bd151a06942ba894f15be29544e784bb154102f60758d0703b2320c8558ae1110e20f405e8887139e15d20eccae10aea08ec0ec836f04fa08bc68289fd110e20f493b95992e22555c945809901fa199438d82c7017a4be4249422f846a07661ad822f01d60df41d08887107a0762121c6930a65090618d87f08477031c681423586de0d6c1be858d2ced08c627486931ff108be53e81a581d6341a086d49b034a15fc18540eb86fa15d4117810d1a0a08c40758317129233d2118c575018e526c5738d691a4108be2ba80c70672340a03ac69b06e601d4a2140c7818e056c443883d045e15d452a835915c22d743668bc6845f056c443857514d2273c683415b86b238fa063c22f06fa08c4063823106fa00540ad80bc84630df45758a6719f908be5708575021a3414ad78887107a02f20bfc30d06fa0d6c53c86792f4e25140b2817f181d087e1179251043e4972117c22f0f161e5c925422fa4a61e34921421f8f22492210dd095212e1e2c847420f8a9a56ea100cffb2b75056e41e888702b65f0467e415b899a04344fe8cfa821b0df40868a0119e90436a608c2c81ef15842d0409787a65d1c04b40d18afe3d0c9688729068239b200dc01b0b2615fc18f401b8b26006c2bf80d10f56563a068c593298203dc0d2810d2a623a144aa84bf0102526c05280b70c9a1ed4068859f1d4903462c9801b01a207442cf89de821b164ca60810901a203dc7a18689034a006c326810d0a8e0f4c0ad859f0e0a07440b6c70102da41ac20c906e82db104c206907a82b7164ca4d80b701d63d9a07bc593003615fc3d8958e815302940518b66803705cc2c9857f0b4202a40ad801b0b26151c068864d0dfa19f434486650ea20ecc0c589df04ca526ca60857f0d02042407b821b1ace05b44aa8201022e4314860840b21910806081820082db416c831902120be102c10740f782da03dc6418309061a30620b6c10304020c3460e40f78316087c04080b7021203dc03c822f0f4605b41188d6713ba2e32118c231038e08d41008369051a3d4211ac117059a40a2118cecd1d2a3aec1698368845f1f843db85a528260cf425481568437042410d8e8512aa02042c740a981a21a3c05486fc82b7164c2a380d107a65d1cb9c8f42821b28442c940f781ee0e0a00dc64d064604340ad868f0d2202dc1308109071e0564344867d0b8219943b386d70f7a1edc29685470e361ca4ba385bb0bea09340d4862305fe0614139810f0df205b400d8e8520be3d5c8318f8520b5006e117801b020613b441c8d568037006c61c416d816e087c11783590626006c5989531142a2e8c0518da702d9006e1ac867b1742006c597422f983a0d7c662867b199d087e56b8313156a0c4c54d801b150d086e05b8f571d7e418c82d841301d504360ad86910d1e04320adc15b04174b440d9c57f0b25056e06881b30dfa0db4271815a836706cc37d820b02b615fc7a187ad0b41082ec0d83210f5a1e8437741b39aea06cc0ad40a98c6a18fc06881a52d121ca41a080a8836703442718702821b09840d7810901c202dc0868f6681a3) (ReplayFast.packedGroup 6 0x16ac00f819905a2029c2799191093a211c02f81c3250a4d148a7936504aa46aa053c2d1063e191c27480a709b616ac32485e10bc6179400f81990bca178c8889001093a42948b881fb1f390b462f1801f2311066625184a10332070c8c48efb015e46842148131217d06664399189229e145c8d3860300c6144c0cc941305a2407228bc85525f613ce888982b2351007e274831f003e17942f185e10c92191c0ea81bd09e63c64906915f225600ac8968847250a4d149f3920f04aa47bc25184a12826144c90542558b5616bc9ee93d904a913ce2c985e309e6164c2f085e50bc6128c250850f005a02bc28b859f248d145e25185e10b2617942f185330a2e147a299c59f202d145e03185170b3e44ea28bc85525f644b42cf92488a1f3ae42878eec8a27180c03191011fc913a6324831f003e178c8dc917f03aa164c78480af0a250c7e27485df2472164c2ef85e30cd217942749133003e192432385c90a6a46bc18f9179007207540de853322aa4e8c8628539108e4a1403091d1262a145c03993a7023d14e60bb93431f4607dc05b453589d2466c0ea84e90bc6192479584a909324e8c8534471a6065fda0fdc47103f62d9a299d1af239202bc780431fa2f246bc8dd81d5063d126624c91fa863f0c7c780452ba312464418491a08a530cf4a3d45239e7a02bc90644f38a1613ca28fceed22be02bc2cf916c89e7167c27945138b3e475a287cf091e763cf478c8ee900c600e44ab450b8a160d2c05791ee8a173c841848f1889e7247448284c1863e487a20dd17522ee0c248bd433b8942491a12ac0652a7109162ab8244835706ac8f88f0d0696479a0d5c1ab015e0c7c90841ab9e360c24791401f83a6075c27485e30c92191c28791830836464c70e84f327e6148428781d309d2178c0eb86490836464c8c184f30c8e179488885e1233217242ef81c1229a4fcc70e851303563ff48ca84c10676465c12a801f0a3e142c5ed45219d1a1532289c5e303a6075c324850f083613a48c986470bbe4fcc7bd447988f24632287c5930b3e074c0eb8649082f105c8d0450b8a16177c2f08f428a17192432184e903ae074c28580811de9142e57f85df160619bc8ca44f39dea0c7c8c544eb8cf211c44a444e989d2190c32484eb09db34841c18afe89d7177c2f184b90c8613a433484f2847f1d2c11f44e98c9213a4130837715dd13a6324837701c212e42f185df0cd113768fd8f2b071648da26ccec9066e3b0a26bc4d909ae0dac1b48f0489b346bc780838b2395135e77e82f92365135678491b906d6474a269d0e106d6434a1f1d43507c656f2136c7b304d91346268830706723c62268cf2106d647ba267c36907163c9a266c07903bd132e79c9225063e4822261c4c323fe0bfc90144c3871602bc92044c1a266603c01c8f0c858b0c6c16244bf96f6165c6af424f8dfe093c0ec44bd86361a9a25dc103189d094e1298fc0835f06bc15695311d0a02041c18f2a848b48b490a980b21c506be156931909763cdc0d7859f09760ab4ba39319035e1674ac78283048a128421b44bb81023a1225bd24305f248c2254c4a9240248c41b58f2e895312a48fd83611e3112a615180af1e55129607e8752828702040a1449fa39646bc18591ba893b46248c8831f1df507ce21b81f306960d3c92144999e560c7c90b42db8e1a0b6a239c4db0afa4e0427784730e8d124e0f6836f2c321902245c7c90afa115c2b680b92b46144c25686130e261e0c2be84db0e8e0334744854d079a0f24a4c800b0d0e02c20f9cf21242e488c2cf82ff243d032e12e80ca834309f414c81a103e65e4c043948524f912062a395ba859b1504ad540cb864625c416681a10196317451d863b0d0d11e677b831f230911d61a583091de1115685f85052321114e2f4889688a3173c01983b2889f0a5483f42578d3e046412b895c835706ac4bb444d9e6e0e1c78c44379e5e3cdc1a18f20883b3eb47df83871f790bd617a8290883300ec01f8628882f106420b8efb015e1284251841d2b7a4c648c4441da31210dcb5080e08837106c1b082a31de1106e77a80af230510668c8834b1df5105e77d83612335007e0af860300c6195442a885b003e40da207c40f0735105636f85b884f7182413d441391ca0f12208c0f70a49103e45a83ba881b4cfc205d4630719102645a83be880f494c91f86dd24b5101628286e488070d64b4f43f589d60fd2200c57d0cea5264211896887ff138c37b86f10cea4fe21fec15901c1041608294dd02c50fe657a8a950cee2c42161c3f905850fee1f881a687f35014b1d43f7940e151c6318b870cae0f7c4bf43f58a8237ca1f9c36329a90f9630a97f687c71bb49bf43e1a7960e6a1efc70d0a1d0f5e1bf8ce087ab0d6434143cb86ce1a0a1e3c5071ed90f161f9862c877f0fcc26843bd87e6135a1ddc3f309a90ece1f99426873f0fcc1e3439d87e60f8a1cdc3f307c10e461f98630871b0fcc26740af882202ba1c5c413015d0e1e20780ae870712fc057437f8a7e02ba1bbc4cb015d0dae20680ae86d3102c0574361882e02ba1aec535015d0d3e20380ae869710140574343880602ba19cc401015d0cde1ff80ae86670ff4057431f87f602ba185c3f9015d0c261fb80ae860f0fd405742ff883602ba17cc419015d0bc620a80ae85db189c05740fb894a))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec17c87448cab41bc17c8ec0899b150c2a387b10f5a242426681a68abb2ebcc059747034d0d262ae867906911926324907a8c833b7476c83691dc1133e79984cf1e290a16039828486870d0c32046538d46073c0ea8bc88c9341cc185906a8c873ebc1b48fc683b70c140ed42a98d4a1964259418f8552063a313d6670b2d164e3138592848751042cc41ab8356090c0d586431e1e0c1c78e464383560ce41b591e886870d0c8ea830923650d0e1ee830b0685190632091be889f37442274641a35a0e1c8de42638ab2098a31fc063245e348224ec229093918b606c8aee8c4f18b417886268c5b18b419982a323d518b631691f28c7b0e1c9114343a3620d0c8d6463986160c2492146358686481a318c587160518b618492128c4f164c1a1838723cd188e2a892a68c3f012c98245938b2647c48f4833723f9164e2c99211061648aa2c9c30706d24862046c08d0b25187633485928c374b542c943e387c6164a30bce610b251046208859287eb0fd42c943f787ee164a1ffc3ff0b2507ce0f985928c0724742c9425784ae164a200c4010b2517ce6fd859288e711cc2c945ef94ea164a245c48b0b250a36146859284eb09d42c9410d821a164a2f0c8570b25175ea5785928b8727e42c9429f853e164a07bc0f70b25046608c859281a303442c94097812e164a2dfc6990b25080e10185928b6329c42c945ad937a164a2d4cc630b25168e51c85928b4332a42c9459f939e164a2ceca550b25166e4ae85928b3325a42c94597ab1e164a2cac9e50b25164653985928b1f271c2c9458d93a6164a2c3cdf30b25161642885928b0716642c94581ab7a164a2bfd5bb0b2515f6ad585928aeb50d42c94573a6de164a2b5d4b10b25159ea4d859285af0b5c2c94561a6e6164a2a1c5430b2515062a085928a8f151c2c944e589ca164a26dc4db0b25156e2d085928ab316742c945578b36164a2a8c57d0b25126624c85928a9f0d849204549909616942c2453f8b262574ade860f12ee150c23c453b8a7614fc79483691e6914fe1c5836b246914ee9028f1705f247e2240c593288200ec91e92f4813b164c240857d0dd202748879434869314e4adf83488a73361c3ac8cbc859b164c26d857d0d2a3432041c2cd0b25014e2fc8053010514d631e856c8a67164c2a3803489bf137c2c94529adce375409e90988a3f29ac28f96f91dc5147e09c8133205508e6250823884c30cdc709406380c6098457743fb8b26167c3d3854707f5145e9aa96d682bb05742c94513a5ea164a279c59302ce12e40f944eda19e14148e34479803e194a23ac47909da11d48c044ed88f211d40578ef289d31d8461e43658c860d92271c1dd25ba059a107c457041d102679c9239067248921ebcd7d0f690f2e3828937034d0ece2708e2286e7595c409423181020ddc073422582723f7406d904e812710241cd408d8126023496d41878e8e0e5cad1919f017228cc3099628829f053c2bf8187017e33920c3c14f0292137ca4d8cdf15ae0dcc2bf8a6925a205741d98ccf0cca338466d84c50e961624a50923f178623f4b1a4149829208c466f414995ae02040a783770292061c2be84db00ea338c112809919524bd402580411b2e3b1408c85b31c420ca43958f011b824d6c09d8f22844b5cbcacc4187999e0f2c67182bb0ec616cc60e835f0d2d052656b8ce107ae089466784e3072607b406a95b7021e15e40a48d37183a338c1b89619030d138e5e182ed06ee02043b184e901ce339441786b111fd089667082ed07ae00d456b83770102053c2be84db08ae01d46718225139e1534413963929d908c60a7949b09c6338c1188ce1006a13b42be86931ef650d408c804727665014b1f9487183913b656b8ccf07061d8c2764231829e526c6718ad7010208c4667876307065cbcb8b42318462053a276cad70102053c0738827107a5664671949b16a21324ad08ccf0dc216ca274c397029e02040738827107a566467182c911ea16cc1a981468997043c08b8157071e31d2130c26109d91276b31852f16cd1266160844d120a0e2c921444d85fe02bc90342c1889a3cba121c36106660a8c78541ff803e4ada070c4d1093100468e380111e42020409e813701c2487c83c859f2646134490b4011a38e07fc90f801120f204b486e9341007e44c414a804123de1dc42cf921706d20b02008d1c703fe487c01e89092646510400891ef20164fbc7dd824301b2485c163c59f0b25090e12182c1a44607548c84243848603841b48a168487471c1e1921f0a1607fe09d813520f2511486e41efa79a2422059d69b013256644228921107e203c74081ef04d605f4294836f2e625674070824125161c6c16382c101fa010c18280b303fe0b4c2018ad683ff56ec3fc81ff04850b261cb82c881572bdc0558a96885347748dc830b238d0f8603283e087671504539431f8b120df4937949485a311bc6904255806e07ee47392cf076506662e7884f25f64bf4473933f098a0f120acd20310ce48ca053c0a702b24884183923282b30da41859214814f480c8f6833723e9018e1bb83831a41007e00f805f82b2164a00fc4e90c920c7c2f285e30bbe178400f920924ae450c01c912d108e4a1402f901b0946132c0ea91a480bf46940ea81bd099645bc250806324a9007e274831f0bca178c2f086490c8e) (q (ReplayFast.packedGroup 6 0x151c12480a6813b04ac83d838b20d50136163803f0f66151c2a18035009a027412f92371e560e2c0d791fa84bf00d40b68121035f0ee4414416d86d609b2090cf1905f2481a04ec2c7007e1ecc2a3854303a201b436182bd2802072c1148b7900c614f2026c2c7007e1ecc2a384c303a21b0c01f8547058e1ecc26181d1006a150c053804d0bb601042d7808915fe51040098e5309f611fa026c4c3269e029a01fc2c7007e06bc2a38543009a0854090809d0d921674171409d809a00fc0d782150bbe150c2a381210c16097c32b809d0a261e9c3d689b32ace1a1c14381190e6e39a42ce84c68243115c1db859a809b00fc0d785470a8605b40d384d700f20134269812d024204c43468119279a03ccb5d404da74a4d6c0ef804d02310af6036945d090216020b6c03f02da01b4033859882db151ca0081af007e1544a3e40a78a220c2a02ed4010a2500fe2ab82c7057a05b401f854700ba06bc05384d70262153a01fc547007e017415e806d00c6242470942bd82da14cc2a38543007e006c18087b7057a06b41a586810b5616d437e826b0d490af602e80a7035e151c26b8131025a1a349e68109057a1332180c05d014e00fc0d785470a860c0430c83fb09ae4f34098812d0d1909b61b48f3682db017405385470a8600fc03c81af0f5a1e9ca1c89770c1e4dac0b683b71fce117413682472c762da40b8426d8bca1354098850e82db00fc2a3854326d6004c02e8533094e15b427d864d1cd256dc9e4412189ae160c0988d9680bb00fc2a38543058e0f942ab805d02a25fe202ec547007e4e949ad980b0b560b1c9d1854307ca44f42b6845f02da0e0c02e801b04da277a02ec07b0a8e00fc16393a32826150c1f28079035e017c3408d67288a071c1c789e32266048413881f70832101c8fd9569089e211ca98928500b9113e0fb95690292211c942805d07aa3a1202ed05f1fbe410c02e93648833312c141905f0626337a1c1c16d007e151cc0585ab274a504c9d185431ace018c1c7801b024221b20b6c547007e0b1c9d1980b0b56150c1f2807700f206bc26b81e103be094c0b681371e56018c00d826d8dfa09ac154425381de012401140a7814e0b1c2a38543007e50e41298dc10c9a018a129c543014e151c01f93cd26d5029e16380a70a8e07be872836921d5029e0d790d4807f151c0d782c701c2029c163803f0a8e19340f7867a814f0b1c0d78547061606bc2a380a684770aec084422793ba4cd2053c2c70a2100fe2ab82c7035e151c2a1878902a2054c29f93412176359c0f7803f0182029c11387ad0f4e070c0ea864d05f6018c19f8419209e113c2eb86530476094a113c49f0c8254c47428295070602947df8fad21fe3ed2053c5470a8614fc6b39341007e07bc85d81530aae0b1c0d782bb04da089c39080ad09061d4c98b872b037606a43f480a72e82018c54780a91f8914fe163866d035f151c34882c70a7e0ab498c97b3264606bc26c453f858e1a442a3853f09860104121444f889e609a29fc5472752011c734864d0b3a14fc17185748d2b05442cc46918a86151c4148691000e52d4349c03507711a462a18547105215441f8945d0b6e16ac2c08a3d17e51a366e086859d820da476446618cc24372340c06d287201e45dc467b80c6384a338c28306ee3a1211dc283097619c411d466d8a8e0382161d793058519ae2a0855a89b313643359077067241ea335c4d90cda0be4839464988fa5d1a288c511060e0da4911430ba3f60c2c91b46418d021922316c1510b01160e2c18d9b06d2364a2c1c2f906d639222a7c0631e55134e32084d307160be4868412184fa01e409097028a730bbc3c044c38a7219ac26183391e6d14e691b9217069e3caa261c3370cd5127e261849e8a2347ec8f78337240d0c2e18592168987130c1838369237d130e8d983372359048e091853888135174382434b80da3a34a2e413982721024122c1391e720b1c912834b248904e679c8139048a02bc163924487a711ac31642459e7204e41b59238842b154426d8f7a827309141e982150272136c2ba861d008e0fb49d484c287db136c30e84570aa24aa41dc4139848a04e410ace7b1c96178c10a413987a609141f692091052126c2c193232632490409c908881a3283406843eda41220a41e9824507da1444c0593232632422409590e88a234c64261c54f24650f4e1228f131e62178c1e985e32f9e15d2122cf3905f2130c34282450cf620a2122c2f905fe0f742888245058e399c08c4245a6460f4c2d582c704891a1617f92448d07144408c467b858e399c1dcc5750232011c48985af0b560ee2261c2f90c42130c16391f48bb710f4156429780824e620bad23d00da50048278dc920a6412c7aa9439054611ac289905115de03641468fdc80630f74018904f20a60ccc33d801f269e4142018c3dd03aa06ec0e381d1207241ec822906306661a043049083276a01049a0908d2882409c2ed82972202215497d912d02ea00c40fb8f610b32327a340c681066e0da48344681a0ee0c1c837467ba0960c1c82644d989b23b1233ac05f031519b61a783371d8919ae91182f91e4119a61be86788cc7083c30e450b8a164692329c7e10ca5142e8d186d9234d1136305847885830b04226924307164802260c50b240213047974661a1aa0c1c872465980f6) (ReplayFast.packedGroup 6 0x3e8c91e9439235e472c01985cf08a2224c44d928510164e840bc82a122a9003e084897300be03f411c8e9f1b523e8491e8f9f001e07641018cce83b3118c233887f10765c62007cdab15de2c0456381d9002e013400786a2847308e4577863115ae11bc232846d10f908e63b180a50407348c64883590ece0c7c69341c18a6e431407e897302123dac0e08aef01ba514469182bb1a490706235846f21821c2c865413d8a5204f40b4d23d008251042cc82ac827b1cd409e8309070e471c036890920c607540b4413da18204bc82d890900da0d0c0ea841a81a3074c09e401f803e0ff431d82030366283403d8173038209c40e981bd0472128c250849b01a21a8432d839304b508e601f81b3141a07c677783d90981070603d813d807e105a00fc07b02e62bbc00f83af261607041fe80b915ba2c5409e837d0652280455e413d82e601ec1d781c1003e4c2c1d986a3141204f20e0c3b300f60ebc00f81c1065607c20e0c17300f60ebc1d9801f261600fc05c81f1060a0704191866504724c6423a4239894608e443982d30cf22a7a0f8c1730d461a740f8803f1dde14a41ec84c128261ee44b9929f29d10ece0b9807b075e1a8c00f930b0cca2bbc3108aff0972074c12e813d0aee00fc3e88eef0a521c6c1ec87b92826130209ec03f02e62bfc55580b9162a1ac4923813d23c10ebe0b9813915fe2bbc3378b02815702ac05180ab014a2dc2124c249243d03eeadf80fa869700fc27a854c86433fb40d3431d8aae3a32150c1b522650536a9a95470ef904166708d5f16f6348c5298be681932b5c5778a91154a294c581407196020c5c56b401b9ae2036406d8eaa802f567c00b801b064616a200dc03f09c2005c2ad857f0c96441c064801b063a1ef42e086bb289e0544038401b8192192c01f801700360c8c70140c98c9600fc2708017019215fc883871b0ab615bc2b2838f0bce1cccb9c85ed076612b40b1814d03760c8c01f857f00361ef4150837510ba034c0f2810519c6333c3eb8b50820b04146938beb18a202941bd8354820b5e941be8e05189d034e56b8b03160a033653e8ab6819309bc19083b30b52179c1fb407187d600fc2bf838f0c960c8c2d484e1020a055c04384ad019a5c540dd816a802f0ebc069838300360d2c00b80d30c9600fc270857f00e20c14064861922350d2e00b80d30c96006c01f87bd060a017c56b8071960a01c4581401781a6006c581834b01a62c1401f84e10ab615bc2bf8383158e29f41be8aef013200fc270830d1b9a31c400b866909d61c6c55b80fd0cca11bc2ca836f2bfa47ec4888e148707017c56b434b81a6006c1858aef00be02ac07d84e720c20c340068a90861700fc2be42a5854a04220aec15d061637c47db430b8a060f1a0aecf731f9614147dc40d38c9600fc270815d0afa053406987bd2806446c30c83e70f0d053636280d5289d034e02f803f0afa192c00d84e1075e0ca406997150dfa189c135854b07d2551c3c3859481a70ca427083af0c96006c01f80d30b5e05341eb8595076617b41e040d382ba0ca4084801b09c20ebc05082d3060a00fc2be856f0c960c2c1c1891107b6225c2718d8913ba09ac054834b01a63dc21c1c30b09c200fc1e083af053e0fac19481090afa394c23b81291c6d0d2ea1684ca861700fc2be864b1f3612b444b96988603167c44342f58492487c31e91ee849318e4124426d883a190c17882a31f61097e1358704849318d4900423b82f24c041e2416d823e5ac4b0a409d81ae036406e8eb6812f48a491f83391e7d01e617a861a80ef06cc335404d8b0e00fe163803f0f621eac3d985470a861e2402686d7012e08ec03c82490a7605b4136807709a6027417c838b00c2457204ec3011e5501de163803f0f66013404e8705047601dc12f409d8a8e00fc3d982c7012e150c026823b049205b418085430a8e08ec163803f0f6601341248f2b012e00fc3d982c70a86151c026823b04920f94269816d28ba001c00982f9013909b62e785cd099e0be48fb40618bf218ac9aa806082db025c01f87b302da481a12fc5430a8e08ec1f885ab009a0b1c01f87b328ba1bf400d815104d653d4154416d809a150c01f87b3058e151c11d824902da00fc3d9810b858e48da04ec2c7007e1ecc2a3809d0652042a124c1d100da102211dc03f0f66025c2a382c7014d025e163803f0a8e1ecc02680970d22130a0d7c489296a192400580070de5025e0e882490e0d0136163803f0f621ecc2a38543009a1f1c0d980cf047606bc04b94b50bd24d3c136825f0646277449d426da96a001c00585e9269e192426c86f30911097e15d85470ce106be01f87b1009a08ec067856b05760b1c3d985470a8606bc12f826d0ce21902136c1ad057a2eba12fc25f0ce21a1212fc07b06d619c432a41af807e01343d8823b019e15ac16387b30a8e150c0d7807b013a069c26983e50c5a15720d7c03f058e0c14221404d809a06bc185803f058e150c2a3825f296a09b43d984dc8617151c2a1804d035e097ca5a826d007e1ecc185836b02410c2e18585470a8601340d7826d007e1ecc79b430b8a8e150c02681af04be52d4136803f0f660c061b4812084db06b415e8f8284bf151c2a1800b000e5aec1f8945d1f0616042a8854717e506be0d782c70a8e00fc3d984c2835f0134163803f0f66))) (q (ReplayFast.packedGroup 6 0xbe419b82f11dc6437414b90e6808f009c000805721a9009e00090d5004e011c2f1809321ba0ccc19c90e7269e3b8a049c047004e000486a8df70c1e55fc771836121ce00fc46580930dd20fb2049c0470c1e000486a80271bee55fc771836121ce00fc46584b921de016437b81c90272443c85689d11ee901662a881af0e05011e013800121aa43ac17c83371dc6524486e402780024354014857c8003011c013855100020f0c25c82a306d619848738ee30c1e00fc15e866308f1011e013855108c200041e184b91bee011c771802d00b210bc86e809321de182c30e84570232177ca1f824705661c3c87990f10c0a176489493cf073d024e013846100021804894889f217e4b3c0e4912f215901662be8026808f009c00084470af9009e00084b9016a011c223843300b2009c2c88d210366599c234826721d90166000864f008f02d4151805921cd000687581ab217e011c7f283d31eea000436f809321d9011e0d580b5097207bc023843121d60f0c7cd90ef0dba415c7ba846b081623b2023c1ab097207bc1e18047089106ae1e18513035612e40f790eb00021b5c36f86dd21da42fc877821d0afa085c3a0805f032d085e25684311fca036c77141bd808623da0d5c1bd035600020dec3c30a2506ae87590bf0dbe43b42e784b903de37dc10e80b708c204641df80f3116e40ac9678342800312e40f790eb035611840008ee3005a1032000c1ab0afa06ac23090eb097207bc218800121b906ae02380b521ce42fc0e890cf027625cc81540b59dc602d47ba81ab01b63f949d880470a3d06ae7718aef08d243b405a8f75016e087485f40b581ba11ac5774057808e12e42ad90a90bc6015c2b04047808e02d477182f906d643ac074d31921a902d602380598972016414b90d5306e07ba02cc4b921ba198419b90a921d5011e01f84b90a8200a486a8047088e10c487590dd00b20004234846b21da3dd401d90bf043a125c05a845f0961016686e85fb09721b5c36f86dd21da42fc877943f038e06ec85690b505c201941f08f8715f60b2c3a790f30c261e0c3c0816b2c2a50ec3f9825a808f00a486a8ee3008e10bc87580590dbe1b7487690bf21de12b47f280db15de11ac7ba8093843a02da02cc5cf1dc603a47ba8033205642fc2e7805901b63f9425690ef0bee09541e240598b9e0b7c1dd8aff21da22ec37688eb21de17dc1e240479dc600a425c90dd034e009c85f80471fca12d406d86f115fd011e0138059037a42d4304840f01ba3dd49d881d30761009e36b90bf00c6009c8768047005210bc22390d521ba3b8c23485d5005a2bbc9ff81bd2169011e02390d52152178c1ed80578096147a023c6d7217e009c87686db21de0f0c2348aef03aa12e477181ab01b612b47f2402780c612e4013855b0ac606cc13386a3095e087410b81bd084a10cc7ba90ad216a435402b8ee2804f177c03184b9005210bc22381bd21aa50fc7718ed30d42087410b8f75004e42b2014c43d1dc6108c86e8059086a439421d90eb0052118402380dd1eea3fb420a90ec808f00a4211843d087610d42308ee321ba016487585fb012500a621e8ee307ae40ac01485570846437402c843b21d617ec21a90e50a8237dc48890ad0ba212146e18fe521de12ac2b6804707964b04247800b07a21b5c36f81f709f628b487640479dc603747ba804726d10f5e21a90e50846437421d90eb00960f5c1e580dd01b63dd49d88fe487af012c21a90e51bee0f5c06e89071ee90f5e230842321ba016421d90eb0bf610d4049c09321c90f2e48883db215a17a496086df21d900ce0218df7006625ca1e3c2c721cd0ee687383b917fa48f401e90d520560e1c87581d70276433a1dcd0e71dc602bc17f90d521d6067e0cf851e876b1c340b99493290a1bf21d7c60f08e108fe16382f482d7195c11f406789560aca02ec67500ba0ebc1ee817306ba0ed40b5854d0b26073c0ea85f300ce50042cb96670dd212721dac05d055a0eba02ec3af07ba05cc3a080672882010402e43af87ba05cc1d783b50aa23dbc22b86e9092a443c30e43b5876a0f740b980e0876b4c641d743b38316161405043af87ba05cc06b816684f709ec9ee43ab83166044050436786ce33b206bc03f0a99027606b809d1e96036c7544343806e0e7a19ac3cb0e0d0c9e2f4893682970eac726414386fe050a066c327019a312c1be835b002a38fc2bd8887107a54c40a5432786b6167c6a94321807e15fa066c0cd064235a45d1857b2a621d52190c37d2d7a59d41908aef066a2cc2190cd69129e2a1a153c03f0ab506ae22581aa854315042084277895a0c8212dc0cf0b621a820bfc58902fd09362e88326844b089413b423f8bce0f7a0ecc45523410706307847882ef08fc0bb41b59ac6357469b8d2682ef32643ac8d4282d7005c01f81730c9a164a079c0f3280a4d840218512801f003c2a8853709fa04f409985070a0a045c9e681c103b20a9c2028e2f007a5584a0280190ada05ac22491bf08fa470436f839108fe239c4728fa125f64a140bb93a1076a06d48a9416b9032070c0b58ca283b30fa40ec8d911e0e08e6a66811883b3154401e9561247a501400c8f7b0a260464058821d221507061268e31007a00cea028118801f14dc27e813d038204cc28085070a0a045c27f897302120a2c007824d2376) (q (ReplayFast.packedGroup 6 0x123423e8a4f0b42002c00396ba81a302bc062806d012e00fc3498162818b00fc04b806d02c602bc414406d815e025c01f923d00da06b4a00945d0656074428989df031601347c1835d0a5e18fa057ce5b06560ca405780c503a201b4a00804d0066054472980d2818b00fc0578026816b08ac04440af815e504c00f40af815e025c01f87b509b6157c01f82c0815f025c01f87b509b6128425183ef02e60ca40e889bf1212156405794e90f8e391400f40af8a16348457f82830419025e0eb80d08127021c042802281171f2c27c811880734d1494286090071016e28c801e80b30ad4148405786b20d9a023c5d10475010e286823302b100f64888453045100e6a118117073900c600784110062003c0ec801f0bde0282018c031001e007c808800103a200e409a84111c8213b40c580a107661f7c1d683a90ae6237c3594039803e003c80881d10892490c8eb8039248a17a42b0859080731b7c2e5800f243e17ec000801f078a23940dd92850f2a45b2018c00f053e007a007c01f085a10cc2138043007a003c90092310fbe00c48b681bb234100c692185cf23ae39e400f800100621e5411e885504724b3c4b988ed1f99003e01e8001026a45fc00f8427007a000409a91b9085a474c21991dd0fbe010c0e381bb2246456c2fe80390b9e04d4007810915f60a2c0cc8178807b007c2198001007a007c213842d078246240df801f084e10b41e0914f0396007c213842d0782011c88885fd007217c471b93f52351011e00f8427085a0f048d0404387ce007a01ed243026a011c8ee40318bfa0b3c28b93a0803f010c0198031003e015c0e8803d058e38da01ec03d17fa08fa02bc043006600c400f800100ae00f45fe8429026a0b1c124405780660004163822d026a1dda021c033058e007c0eb80570002010c1164057803e075401e803317fa00cc01882c70a55010e09a813c806700c400f803303aa010c484806d2336462418391908087007c01981d7006200040218e13045a015c02c812d20f20c1c8384059a38e0c1c8dc405783ae0754310803500da50e4a008513051a394c0ba8aef025a0842019c01f0062029c03689090066110470940338062000400f80a700da2424019812d00ae0da48dc81d12311015e018801f014e01b4484865f008f07448d14033806641c2021c12f20e20a8c840403386d2423a018c033003e48f401881d103ae46448d18337233500c600f923d00660004021843f008e09842c58030808f41e409691c680874c8c00f8041247a090a019c01f09b60ab200fc01f058e007c01a80430c42130c0238f2b06d23c640198557007e1534ba38e8d0dfa018a019c6210065011e01f8621006a0e2c17c91fb008e1a0c2a640438002010c79b8057003e035c0218f37003e00fc23c80590dee3bea02cc0431e6e0164795801f00b63c8401a831d003e010c79b805901163cac01f847900b63c84381809309663f8c0e98170812700d4146408b9e56016c79093191e3200d475583d3051a3ae202dc3dd2632134202cc0431e6e007c795803500b613442f1805880b7007c01f80431e6e11e401a805b0115015e308860f0c1a3bb4790809705b2142413d4043803e010c91b805727b624ea02dc5510c1e016c14293f880af000409884d503a6466a021c01f0002010c02b80e1007e183c0e0836b006a04ac098907109aa07342ab912b050a1484259920b012604e44e88fe31f65024e37b91888117183c2a8861d08ae1ba410783b680af007c01a85e32632015c02cc03f0b360464226834b0f1d015e98c803f0382154401a805b00b21bdc02b405b807e07042a886e900af443ca21404386d604840218047a6461962021c01f006700fc2a684c3006a1a0a00fc01f004f12a40138033008648dc1b08f3680870bfc1788f2a806712a401384b71e5d009e2ad85512631007e00f82c102e600d4000851f227e012c013835d06fe04cc1d98f37086e3cf497c8263084217347748f3f0f6a149c12280cf02be17e43848d591abe1b1c333828b1205009e16081731e5e490c1a78081243e2bfc21082450db20cea00fc01f07ba067c260401f8002009c00f81331e41007e013801f000e05cc00084a3038212842158e5b09b6147c29481330556073402187a90f5e3ae479d80331dd23aac79f852300b6057c2ee808b0bfe1c2402381d32d41011e57f8b050d561ac40624033a6323c62013c033243d007e0b980271e5e487c00f81c0806705cc0e08f2f003f020426d801e804f05cc01384c1038200cc28f85290f5250142934033898205cc1ae81c107661ebc294402789b64282000c00121ca136c00090e509be000487283c7004e43ac1c382ff21aa0ab477140278002439401384452152435401990e706120ee486e403380020b1c872402780024394163800121ca137c77190e7015e03a2000c00121aa009c02b80470126005c00090d5005212e407b80330a4a059c86e90e7004e17bc44b80a102da140c8794093800243540238029097200cc808816721d6009c2f9845326d202d2019c04700024354213802921d6147c023800121aa00a40498591004e00cc30f80b59eea43b436f82d08127011c00090d5084e3b8c01490e7004e12e436b851f0096537401990f11eea1e5c06e839111d222e41de855b08de4c148764047804e000486a804721d6) (ReplayFast.packedGroup 6 0xb14006959f04de099416983050316005c0b983490265029e02d81730bc21bb400695a90921016e13580b700b501861a68d4c805b00b4571405b801a193c0b986d700b6000403083050262029c0b88f371d563c6479580bd1f0a1bb42fb8f3a814f003c006864f02e61b5c0dd8431014e3eec90b916524465afc8f740a780020184096801104de062c08a805b001a193c0b980a71f663f147e88f670b9e370c05e86ed1fa9029e008826f0316567c03940618002016c008826f0316003c006864f02e61b5c05381bb03a210c4030915b23ba474c8dc8de5238d029e006864f02e6069c08b959f0dae01cc7d98fd10152173c1e282650bea17f403c80a7021206e47a9812b1d3502a613288e711ca4bec94293a1014e06e40e28e9b1eee04ac126902f1ea5029e74f8f8b02564b740d48f5700f20422030c00d0c9e1b5c0dd81d108623e2c7d28f9f1ed63e8430485cf0072104a02dc01104d6003c2ab800d0c9e567c00b805b0f02053408f8061039216dc2de82b3095651d2030c00d0c9e567c00b814d2926072202dc00d2b3e0044137818b00e6003c32786d700b6029c0008fd91f663f4428485cf00c23eec7c6843103723aac0988fa8814f567c137818b00e601c6006864f002e3f647e887930f163ea425e8fd680b7567c008826f031601cc01ed59f002e05cc7ec8fb31f8a048c6cf812e801f0044006864f2b3e005c0b985c30b0e028401e805b0f02029c135826f04ca01cc05b815d001e05cc00685c30b0e193c00b96d300e1029e006803d02e6156c32781eb00da029c193800f801e058a02dc1730ab60034327805b03d601b405384ad28e9029e006864f02e61124808930480b700f40b980110b0e028400685c30c9e567c00b826b04de099403980b7071e055c02d81c9029a4eec038c21f0209016e0b985870142567c00b9493095a057201ec1730b0e00342e1864f0b5e16f402d803d04d61a940e4838f02ae3e6c256889702cd00f602d81730b0e00342e1864f03d601b4aa394751f3612b4694803d02cd016e2d78173001a170c327805b00da1b140748163001e112202dc00d2b3e005c00887810b7a16bc0b9855b0ade161c05085c301ee193c135826f00e602dc352815d039212b40ab83450e321c6c0908fcc802300340b983e70541003602f959f00b6029c5818017160258fc55b857b00e22b5c0088173160a02cc4958669158e0264332824106362a4400697b922f9029e02d801702e6161c00f80a715ae035c28d81250a324e7456380e101a22c12053c0171601016e0088173003e0544729819d1e05009e132826f04d6005c5488aef04fe5684420886107e606940f38a9e8023016c013801080e709bc135805d802e029a02dc011036e48f4289805b035a017403940a7874a03ec0cc405d80b605cc06b858680b700440db923d03aa144c02d826504de09ac0b9858704da02a4064401184d600442e9805d03aa05cc15680a680bb166c3768574802308bc13586f103a60ffc028805d0021009e0b98027003e146406b422f82e6130a0d0c31b034108b601f848a844b01ec112422b82e60a22114c2810585088612b859880cb137c110403980ca00e210ec3e30a2508661ca8492842f00fc497421182e60d92061c173018502f60d980bc841f00fc388420d8c9e181a101c4df0e4507ce0b9864483df005c5bc40e58aa203920ecc4df226d07360b98996817f06cc05f41c982e61bf20dac03f0f7506be01f87bc835700fc3df419f86be0ae200bc321002d01ce03981730b5618dc30a825f05521bf2039c17300e625dc25683f10dfa1c14135953481a72bbc1358a9107f219dc56e95bf162903461bc89fd110a49d4b64805081670d6c1878b0501a654dc33488870cca20f42cf80b30709005e01f80170066193400f80d10f7a504c17a41998ec64184577418fabd2395a0bfc18f049d05de840813b23a500c60b38031052504e6adb8aef0272137c1ae808109be00cc2ac803523423cbc0ea80c50f7a186423841398b5a04e4031835d246104e626f804d0b5a0e6496f8d2502724b7c3c482cb1a4e080c53e8743053230e2057c4df0d6a062c2a080ae82eb0d641d0413f86e604fa0b6c4df015d05a626f8fc482bf1d6c0118737068e53420acc59b08ae15440ac86130cba0aca014c2d500510566389845709b612c42cd857d007e122ca494139827a04e427e86e70eb22c147c98ce4827b2b1c6528c911a6e328209cc139036a2c1209cc13919be338c6678d3715ad04e61ac831e826b357c6708d61194629040bf40d983160b1c91f808901b2000408b8c752b7e329a099cf3f241e00b40e981b9038a0cb492981a722e6451c14584ad0bfa101c02340d99d22054c0a8901d01b603648d58f3f1fb25b9410480f5043103a644b80e91222001c893412f82ee2ed2006caef15222b5c581800d1609048629b822f1ac25e946af40e982e608d200dc0e9003635c406e8eb881d3006c7a640e196022b1c3a68b0481a300cc01f93190abe1efa057c29d2cfd025e580808995ae56fc582406d82e61c12019c03f012e01b405781670b2601040448069006502be01f809700da02bc062c16905e902be01f809700da12e40f9406d815e025c03680c5064600fc24c8bfd00165b9400f40c5815e01b426d882880db00fc0628551012e01b40b180af01a2)))) (q (q (ReplayFast.packedGroup 6 0x3eaa012c00d0c9e3f42011c037001a1b5c1c885cf03f5004e006864f02e61b5c7a08f611eba0e4447288eb268a20742d38f5b0862108c74a802d1eb10046000800d0ace04341fa818b0012001c99a800b02a202dc327959f002e05cc7d483171fa23d9c56b87930b66394c00d8fd906e2071c3c082f3057d0026acf805c800f0034043800107ea2774004800b02a204342b380b70c9e001c00881c90cca19f40fa801300431f1c4984013821a00040a88567016e05cc00d8026800f0034043800700120004327801702e63a740f1825303063a1413f8f5680230034043800107ea27740a98567016e1f1c0d9864f2b3e005c37680bd0c36082c067833f262e0ed417d84a70362004c0088ea71ec204dc7d24011801a021c01286d70bf2004474a8e9f1d320a54023401382e602747428f64802317e400887931f51004600680170dae0e444729345160200340b9820100fa04dc1cd8f5a801700341fa818b021a05cc00081510ace02dc00581eb03a2006c007d59f002e025a005c00102a600341fa810d02e6161c0a88567016e1f1c32780170cfa002c004800713ba021c0fa82e505de0c6c15283510fb6003c3768e9d00a9003e00680870c9e05cc03681c5009e108c25a400b8016000400683f502a204342b380b70c9e05ccbc5841f004653443e381b306820254083400b8002054c2b387c7002e0064005801302360cb430d83710cfa07d44c640018002004c00580190052008400681eb0c9e0734036800f0aae004410686bf008a012c02c805b2b3e005c04f9475023e019a02dc00d0c9e2624bb2806a80b3012c008800d004207ac000864f00da1afc02280a1041a1994acf8017060a0c9418d805905a60d22025c00d004207ac000864f00da1afc022820d0026002c00c81cd0022567c00b81090d4e012ca49878f0b8a17ac0fa805b0ad203e4030809f00d5018600b814b06ea57b4196405b801a00840f5864f00da000408480170d7e0114353804b0f1e0834a41898900be0cb2025d031050d011603c85bb021213e4a3c4001801a00a400080b7008a0214043815e808b0114a3a8029000202dc022804b004200340f5864f00da07340078557002e05cc25684ab04565f840f993612a26081c35280791bc62d24006864f002e0156742821b160100060228021001a193c036800f0aae00442b3800128ea0e3c255806100aa24f42b684fb07921c3c17e8303063606fc00b817324ba2d2473140558052003401081eb0c9e3fb482b822a80031d0c0088567014201140108211001a07ac32781cd00da003c2ab801702e651d41c784ad0956018418182fd0b8e06fc18d933b04ee00045a485091cc6489a022c04b0052003401081eb0cca193c03680112b3e005c022856704220284074805500be0b4c02d834900b30044050959f002e016409a405b801a193c00b81db02fa25ea02cd59f002e00443c080d9001d01160258029004200340f5864f039a01b4007855700220114bdf93792a8e17a427d805503ba024c22f8e2b0ad90156006864f02e60152022c04b00520034327802100da07ac0b9868901d2011402ad2dd206a069a022c029001a193c010806d009607ac34480e92b3e005c008878102e61b5c022833d0bae01540c58155016e016c19682b7051601e439680590bea185419a80c12696011c134405b8052003405b864f0042078451d808502bd0156006802103d6193c03683a7030a1afc03c404582ae00a4006864f004201b402581eb0d1203a43e381cd001e155c0088017012212ac1158061010e0d44986837106da031a01cc20d001900a6022803907ba00441d5802101861184006864f039a01b4007855702e61b5cab9802b00b610f4014800104d2015428480a680b700343278173034e023404940458042030c006864f00da022c3c7403980720084006864f00da185400884ad001e108c21881eb07560604354959f02e6083c2898fdb03ba0784182804503220c947818a9115ae0d5c53f8b0480970034010820c80730034327802101860734036800f0aae00ac914800d0c9e488c0b992170042030c230806d001e155c36b84570f1e0e3499d88bb244e23ac21c402b8c26115c1594021801e003402d843d08460044327959f002e1b5c054811f00423c8479b85fb005624441ed8ee9004a012c0238ecf05160a6c16d8f3c8057005cacf811f02b1008600b8011001a567c054811f001e016c21180210762012c0ac83da804300ac000812b002e0044006959f0152047c010800f00b610f4132826b0aae193c0dc81c506360ba417380b300721d1473f806e8167155c81e89ab00df012c158853508b20f6a01cc12b001a1b5c03788e50072042482340a98002003c006805b087a108c008826f0316193c36b8269005204c4015850923ca06e40e28531228e00e4472806e80570004098812b0042003c006805b084641e48e3831b02110086007800d00b610f4211801104de062c132864f2b3e005c0b9878105a600041348029025604c401580210ae2142490b80dd080500ae137800d002e1b5c91491e50bf607141969147051600ac02340a78b7248fa02dc05b0a26016c22b80a704de003c2ab87cb0ada1c5c99d805b02e6178433f868b0b6e0acc143868f04ca3fd43768665002209ac00684af01e612cc39b843102aa588c1a883752ed6) (q (ReplayFast.packedGroup 6 0x5fa018d32902a200c2012c4df002600fc01283e700ca054420840258026017c012818b19ca014c26f8071009a338a038c09b00e22f04b608927107a49dcb8895992f7a555c94580fd013224fc60d40718b1a49d4b608bc2804b017c0c5801306b201c4039837d0b1238fc5128025110e02a42cf8bd28153137c0268be880e7137c0268d630af6026c4648073188a28545ef95ef0eaa1c6c07e8e2080e7167c4439261261e2ef41208baa80e3137c026810500e601c498780a9110e167c016410586b2137c026837d1c7e0094443802d0b3e0122050c07d016e01fc0ad888b105605a406840138142046c02f81190026045426d8551020a0d645f38e19110a221c93a859f1abe0b5c03a8d610106041a050c11b0232004c08a810506b22f9c5bd837b014212fc2a98473144a358208dc1190026045408283590c5e0e8444288870b3e357c6518be702362dec42c81f91ac20b24626411b89b61544082805f017e01d46b08083046e062a08cc05f022a1674041818b01aa160435486d3020a0d640868d60822b045408c92df1ac104660828d2301522f9a08ac10506fa348c0128104821b0df471f85891bf1041eb60818a820b017c67040fb823a13dca4440f9829e2d4201cc02d00722c9ca92837d06f202f43b38058813b0d6c04e40eb8c6631ba03cc0eb00f103de1bc80151a4d03c66a280eb198103bea98866f097503ae1bc830d014503a6042873881cf16940da4011806600fc0089413035d001e09f80068003000409e401b8036001a02bc00100ad03860a1800681bf089400340dd8002070206dc3d5000d035e000844c81a7000423c40d18462001a031c00100c5033e264800681970ddc00340818102001a064c00103fd031e0008282818b081400340c38d2e001a05ec0010711019600080648167394c00340a997c6001a053c001032d029650d8006814736b400340a1a4d6001a04fd687000d0276a4f8006813734dc00340979d3a001a04ad591000d024e48c8006811b5614003408babc2001a044c09b000d0216051800680ff0294003407d898a001a03cc001197501ce0008d8480e30004600406f80023572036c0e7000d01ae06f800680cf0004351406180fa001a02ec07f000d016e06e800680b3000465c4055800231e2029c00119bd013e0008b788097000465040498002356a023c0011a9101160008c4a807b00045a9403980022e5201bc00104e100b60008d208057000467640298ce611ea013c03f00664d04777402594ce001a00bc00119de001a009c0011ab1001e02f800715ad002e51986470e6606aa003c00b000e004c15d8aef156e005c582837d1401008e087801e802f002c009800705762adc1898aef0ece2b1c1bc80172b862a4200bc00701e2004a003c0071601004e0008aff00162bbc5818e571242205448f926924c25ef4009813d04820e12009c00115fe002c5778b031cae248440a81a324c24c3c5438aaf1a222a6a003c00100162bbc57f80170002002c57f8aef002600040118b05000e2b1c3e3800b062e2bfc1cc8aef0112062c2bc89fd18e2221474295ad10ca008494b80bb03ca5a4c552402380460004003800b15fe2bbc56382d70025008e000800b15fe2bbc00bc18f1605004e0d18a90800f0004009839906f2002c18b8aff15de0d642bc8e0524c22adc4428889059249d44078b05298e001c55280d5015d004e000800b15fe2bbc0758b0280230314279400f8b3a0354adb80cb13ba003a005c00b0af9003e26d93f90da21b2c22b84b10aa20fac6b5808b0a921a1c1e68214801b373433c942d110e1c6c3328099107a36f4b09400b89b6115c2a8800b0f92003411694ec801b035c00586d308ae00fc1c185510a822c04552831706f6163c58182cd030d002e01f83830732002c2a0809715f5002e06b8035003e145408c40098106007a003c00115fe0bb43a6837f0f3d0006000826500710006003805f0012002c04c80a100020544acf8173001e394c135821d00e5002e00580090002054c006864f02e6004420f8013016e11dc1358211025207ac0368ff504461ab43c7401382e60004006864f001600449e9800900be054c0a88007002e15440c0857f0412004c218821527f2206c35d868b1fea1bb401589371e061ab4548837506360b144c3816f17ce058456d40138d2a0002008c00d1fda07ac13580b7080215fa005c00b0a26002c006857f0002054421185988017001c004800102a20034327800b0a3a089c07793352ac20424024831b03be0bdc006864f02e63f447a68fd91f6601c400d80531d55002e00380090142000402f815302a20034acf801702e6002cb3586a7280e00449dd81eb1fa6034c00d81d1220a06ec988803c8023005c0068007001659ac004959f280e1a9c050864f04d608443a9806d01d200f2005c00102a205cc005826b1bb23d9c7298e8480170024000800d0c9e00447d4800b00263f447eb878b1fb1004eacf80170a710046006864f00163f443cc8fd68017001c02f8017020900260008151001a05cc0ec866a800f017c0868001001a0fd40a88567016e05cc2c3818b0016002400393350022004c7e28567016e05cc2c3800d0dae00941c8802311ca23a49a288b9004e00b42d380290776108c06d8ea0805b3d1c09b8e9280533a8c09b8fa0804f176c2188f490b4e) (ReplayFast.packedGroup 6 0x42ec01480cb004a007c002400780060034003837f0052004400380dd01ae0142003c00109be01da002c07f002900060008003004e0c5c1d188870b3e000c0028027062e00b401183a31112203c443883d110a21d40049637010603945f4818b01e60dec29b800709760dbc3a9817d031a3292003c003062e0d64721805b028d0016001800d004e0c5c0168023074622244078837110e20f4442887506b200240fb80310e8600cc487879f0c4a00042728035149200e40038141028e018402e8089007a44cc9a18847000a04440898ca50ef2062a01ec17d0212413c0e2905e8073000c524871b062e0d640fb80fd0206040407f84bb0ea605f410c8ca5226650245f48db902f205ec13982dd108e1f14434819503d2001201ac003004e0c5c1d183010003000c01383170746221c41e809f24ee0d6400040338006009c18b83a3110e20f404f927706b200cc000cd250af65c4400087d4806714b42e1802c8063568c0114001800603f4013800d062e0e8c443883d013e00240778d250ea615ecacc817d000202641bc8748805b000c0088023001a0dfc01480d701921fd2011c003004e0c5c1d18889106e008c0018027062e0e8c4438359005a020c0c586b50b3e358a016c003004e0c5c1d18887107a027c442927506b20024692857b2c7e5664b88809901fa349c61c95bf06fa062c3a480af01f60622013cce3001a026c6678009004e000c0c585372c7e30742a8817d048231d418881170e9e36bc48580fd0e36502422b9648804f020c00180270019007e00880d30c22032400f80131ace01a40ea81d7039e0e3c17d94010c51009e1bf800b00510026004800d19c6022c5a84009800655dc18b83a3110e222441e8837011a009c692800903161ad40078d62804f000c00683170746221c41e808d0116167c5b3400d8006009c0298317001a0124027857b014900360018027001a0114b1f8048801b000c18b802700ae01242bd824100960de400697ba804f014c0188033000600440638045062e06cc05f806f2b7e27f41be8c71008e221444480a306aa154c93a8837005a0264a4a8027254a1a6c2df874d0a8257dc39e804b079e049a019c03100060c5c0d982c900de56fc1be8047014600b404184db00e900c6001805306b20c5c0188045009e0b24052806f0aa656fc0b2888d008e1d0c0258125063640ca018c0e9009d009e001837f004d00ae0d095b68017004400540298006032c176810b2485008e01180e08027180c79540098006020c0098008804f02040a2402580060dfc031801a803b0b1c7e2401b9f8a0b1c7e64017a76a10c40438513271e1662009c10f01c100463c48002801f568c2be822d01ca4e9c389935a8017037406b859a8007017c009803f00164b7c007800300c602040088017003a04e40c58d35090e05d4445882b00da006c04c830d0626066c605401d802e017c66740178006018c02f81490102005a00dc03304ba45fa00bc07f013e2104415806c8023017c009800b001e000c00b95b7016e01fc7ce802703aa004200bc08100c6005c0cc8b4f00360d8c06182bb2a61005e01692df007e04e40c58d35090e05d4445882b01a200560428b6680074b7c06a803f00be137c0268003002a006c09c818b1a6a007400b8d24803b0df40ba926d02d9006e0168cd7169e007404a401589be013403380b700fe006c00a80250052253c01e402980ce00a47e9402596ae1d94015401589be013400a80a1007100561be8093002a07ba00dc07f00ce02dc05e8fd28007137c02692df00be000c00d8cf31a8a15e407888c901d5006e26f804d25be15ec00b8633003623246724017a5be005c0168cd901ee327200bc017013601e200dcc4501360112001c1ed09be0e4cadb80d5007e017c3288d1104ba4bb412886a90d961b440c9800304ea037c018801b004a0334022809b183500960128a7d0f8631cc2bd8034804b1f0cadb810f0aee009401a809b00a900964ca809d0095006e26f804d0036313c01287c318fa15e401ac381033d00c6b3482ae804b01fc2bc80db06fa50b418680588037137c02695b7021e035401f8cd719360d6409c80e303161d0c101400f8016004c2ce8083001e017c005801300362d44029805f09b601340458ce28037017c06a85810d521674041818b25be0d64086806f16fe03542c086cb0b3a166496f95b70106136c02684570aa20214045873918de0ca43288275015a4e1c98b80e68017004c00d85a30026006c02f800b006e02dc01280fd1f3a137c0268199015603141ac8e193046221a012c4df016e017c01b803f0166054471b401b80be002c01b8013007e00cc04091a122fe04ec00f8efb288a4162005c013003600cc01a803f0afa007c031815102a6009ca2296b3004a002c2ac80110c8e0ebc0e181d50c7613a405a8953048d009e040803f0afa018c00f8033006a3cac2ac80110c8e0ebc0f8400b803e054c01f857d00c6002c01980351dde5acc6b380250ab24c0c008805103aa0b8c05a402582ee48c2005c0331cb60e5c3b3800b003e13c44ee8026803707dc009803f00be137c0128e5b01720e5c3b3830b04b20a9cad1818b1466172401884ad07d64e9c961822708ee03d4059801b0426074491e80c10c2e4e1c9a5934302d6213c97d92fd11ce010ca98912f20e1010e021839100fa))) (q (ReplayFast.packedGroup 4 0x333c001800f000a002c03d80070316000400683590d6a036c39c8d27059230e2007c003001601ec003818b0002003400a83590d6a036c05f8d268017000c003818b001e004c00583170d6a0e8c443883d011a349c001800b062e0e8c443885f107a221445f80070316004c35a800f000200445bf808501d202940678c510aa6155407e837101da329c13e802103ca07f40b7831b057d00460018317074622244078887107a1ad4952871b1642329c2a280990e72051c2528c50801700540018007031614dc0068011016e0014005801a8023004400180090026003c003818b00021f1c00685c319ca2d442c4874b010a00741b8861b0cca0a3c5e1802b0f02036200ec003000e062c0078ce50e9614dc0848c1d0b66416418a802f006e035426540138002004c534801c803f00040038544803b000c004801309ca0d8c1ac835f06a60cc4197800f000e062c00087c7165a2d6493c892910ee23045a0802100560bac7c080370122025a009c003000e062c29b800d002601fc03e801d016e006a00ec359002b053c000401386b2333a007c0030002001c007818b0a6e003405f82c9000a02dc7e68109003a3d9c03e9530801701f466740098006001c0c58537001a032c040801300060034003818b0a6e00a40018007001a062c29b80810016) (q (ReplayFast.packedGroup 3 0x43c08b8011059202e4ad18a690b0e4e9c60680a709de085c36140118006003c0008005062e001c0c5800b00f60e8c444883704f2045c087888b10560d6435a8ca728ea02ec0358099010a15145bf400f8006002c03d8007031614dc000800f183a0c540818145106a20f406780f8801f00140058007031600043e381b3001a0dc418c82c9001e00540088013049619945a88ce506c61624289828f247a01041108bc28027002c0028009002a005c2be4011807606f4058801908b6188c0479649079213ec1a8933b0452072cb9b400f810a02645a8801f000b000c003818b0a6e003400780b7000a004403e801a8023) (ReplayFast.packedGroup 1 0x17c001800d0002001c0c585370012002c03d800509ca003c18b83a3111220dc0a282790206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39041 : (runProg 6 (evenMask 217) (s39041,get4 s39041 0) p39041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),Z4550,(R (R Z7753 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1825,Z5583,Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R Z6404 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3596,(R (R Z7271 u64 64) u128 128),(R u12 Z159 12)⟩,⟨(R u93 Z1287 93),Z4730,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,Z5663,Z1960,Z1960⟩,⟨Z2764,Z6676,Z2764,Z2764⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3842,(R (R Z7500 u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1411,(R (R (R Z4886 u42 42) u72 72) u106 106),Z1411,Z1411⟩,⟨Z2196,(R (R Z5769 u42 42) u106 106),Z2196,Z2196⟩,⟨Z2889,Z6831,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z922 84),Z4358,(R Z7643 u24 24),(R u84 Z922 84)⟩,⟨(R u29 Z1566 29),Z5494,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z5869,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3048,Z6952,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7177,(R u65 Z32 65)⟩,⟨Z1140,Z4604,Z7782,Z1140⟩,⟨Z1845,Z5603,Z1845,Z1845⟩,⟨Z2628,(R Z6472 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z259,Z3645,Z7311,Z259⟩,⟨Z1333,(R Z4816 u72 72),Z1333,Z1333⟩,⟨(R u103 Z2009 103),(R (R Z5689 u42 42) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2783,Z6721,Z2783,Z2783⟩⟩,⟨⟨(R u79 Z555 79),Z3879,Z7520,(R u79 Z555 79)⟩,⟨Z1446,Z5426,Z1446,Z1446⟩,⟨Z2235,(R (R Z5798 u42 42) u106 106),Z2235,Z2235⟩,⟨Z2959,(R (R Z6855 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z967 84),Z4418,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u84 Z967 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5511,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6020,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3080,Z6983,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z7216,(R u65 Z65 65)⟩,⟨Z1175,(R (R Z4661 u42 42) u106 106),Z7818,Z1175⟩,⟨Z1861,Z5622,Z1861,Z1861⟩,⟨Z2666,(R (R Z6532 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z321 u15 15),Z3722,Z7343,(R Z321 u15 15)⟩,⟨Z1355,(R Z4838 u72 72),Z1355,Z1355⟩,⟨Z2044,Z5707,Z2044,Z2044⟩,⟨(R u103 Z2821 103),Z6754,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4016 u72 72),Z7559,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1486 93),Z5443,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z5814,Z2273,Z2273⟩,⟨(R Z2998 u106 106),Z6884,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u84 Z1024 84),Z4466,Z7700,(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6172,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7011,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7241,(R u1 Z102 1)⟩,⟨Z1231,Z4692,Z1231,Z1231⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6596,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3773,Z7371,(R Z375 u16 16)⟩,⟨Z1384,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1384,Z1384⟩,⟨(R u103 Z2062 103),(R (R Z5735 u42 42) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2863 u24 24),Z6773,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,Z7598,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5470,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),(R (R Z5851 u42 42) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3029,Z6911,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1040 84),Z4504,(R (R Z7729 u64 64) u128 128),(R u84 Z1040 84)⟩,⟨(R Z1788 u39 39),(R (R Z5566 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R Z6248 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3207 u128 128),Z7047,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z7130,(R u65 Z20 65)⟩,⟨Z1124,(R (R Z4563 u42 42) u106 106),(R (R Z7762 u64 64) u128 128),Z1124⟩,⟨Z1829,Z5587,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z6420,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3616,Z7278,(R (R Z189 u72 72) u76 76)⟩,⟨Z1304,(R Z4801 u72 72),Z1304,Z1304⟩,⟨Z1967,Z5668,Z1967,Z1967⟩,⟨Z2771,Z6696,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3857,(R Z7505 u24 24),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1416 12),(R Z4897 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,(R (R Z5773 u42 42) u106 106),Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z926,Z4366,(R (R (R Z7651 u24 24) u64 64) u128 128),Z926⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5498,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2394 45),Z5964,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3052,(R (R Z6958 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,Z7186,(R u1 Z37 1)⟩,⟨Z1144,Z4610,(R (R Z7796 u64 64) u128 128),Z1144⟩,⟨Z1849,Z5607,Z1849,Z1849⟩,⟨Z2649,(R Z6488 u24 24),Z2649,Z2649⟩⟩,⟨⟨(R u14 Z264 14),Z3654,Z7317,(R u14 Z264 14)⟩,⟨Z1341,(R Z4823 u72 72),Z1341,Z1341⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6729,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),Z3883,Z7525,(R Z562 u76 76)⟩,⟨(R u84 Z1454 84),Z5430,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2240 u111 111),Z5802,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2973,Z6861,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4441 u42 42) u106 106),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u84 Z971 84)⟩,⟨(R u80 Z1640 80),Z5516,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2505 49),Z6059,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3087,(R (R Z6991 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R Z7227 u24 24),(R u65 Z69 65)⟩,⟨Z1186,(R (R Z4665 u42 42) u106 106),(R (R Z7831 u64 64) u128 128),Z1186⟩,⟨Z1865,(R (R Z5633 u42 42) u106 106),Z1865,Z1865⟩,⟨(R u84 Z2670 84),Z6548,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3741,Z7347,(R (R Z325 u15 15) u39 39)⟩,⟨Z1359,(R Z4844 u72 72),Z1359,Z1359⟩,⟨Z2048,Z5714,Z2048,Z2048⟩,⟨Z2828,Z6758,Z2828,Z2828⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4026 u72 72),(R Z7567 u24 24),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5839 u42 42) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3003,Z6891,Z3003,Z3003⟩⟩,⟨⟨(R u84 Z1028 84),Z4478,Z7705,(R u84 Z1028 84)⟩,⟨(R Z1736 u42 42),Z5545,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2522,(R Z6188 u24 24),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7017,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,Z7248,(R u65 Z116 65)⟩,⟨(R u84 Z1238 84),Z4696,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1936,Z5649,Z1936,Z1936⟩,⟨Z2738,Z6616,Z2738,Z2738⟩⟩,⟨⟨Z406,Z3795,Z7383,Z406⟩,⟨Z1393,(R Z4865 u72 72),Z1393,Z1393⟩,⟨Z2070,Z5742,Z2070,Z2070⟩,⟨Z2867,(R (R Z6805 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,Z7612,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5475,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z5857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3033,(R Z6920 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1056 29),Z4512,Z7734,(R u29 Z1056 29)⟩,⟨(R u103 Z1797 103),(R (R Z5570 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2554 113),Z6264,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3232 u64 64),(R Z7083 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z7150,(R u65 Z24 65)⟩,⟨Z1131,Z4578,Z7769,Z1131⟩,⟨Z1833,Z5594,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R (R Z7286 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1315,(R (R (R Z4806 u42 42) u72 72) u106 106),Z1315,Z1315⟩,⟨Z1972,(R (R Z5673 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2775,(R (R Z6712 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z515 12),Z3866,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u12 Z1423 12),(R Z4901 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2217,Z5781,Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z6842,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z934,Z4378,(R (R (R Z7659 u24 24) u64 64) u128 128),Z934⟩,⟨(R u93 Z1592 93),Z5502,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5988,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3060,(R Z6972 u24 24),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z7204,(R u1 Z41 1)⟩,⟨Z1148,Z4620,(R (R Z7802 u64 64) u128 128),Z1148⟩,⟨Z1853,Z5613,Z1853,Z1853⟩,⟨(R Z2653 u20 20),Z6504,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3675,Z7323,(R (R Z294 u72 72) u78 78)⟩,⟨Z1345,(R Z4827 u72 72),Z1345,Z1345⟩,⟨(R (R u103 Z2025 103) u111 111),Z5699,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2796,Z6740,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z573 12),Z3963,(R (R Z7538 u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2248,Z5806,Z2248,Z2248⟩,⟨Z2985,Z6869,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1016 84),Z4446,Z7690,(R u84 Z1016 84)⟩,⟨(R Z1654 u128 128),Z5523,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2509 113),Z6084,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3094,Z6995,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7231 u24 24),Z88⟩,⟨Z1195,(R (R Z4670 u42 42) u106 106),(R (R Z7841 u64 64) u128 128),Z1195⟩,⟨Z1870,(R (R Z5637 u42 42) u106 106),Z1870,Z1870⟩,⟨(R u84 Z2674 84),Z6564,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7354,(R u79 Z343 79)⟩,⟨Z1369,(R Z4848 u72 72),Z1369,Z1369⟩,⟨(R Z2052 u39 39),Z5719,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2832 103),Z6765,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4035 u72 72),Z7578,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5457 u42 42) u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5843 u42 42) u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3011,Z6903,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1032 84),Z4490,Z7710,(R u84 Z1032 84)⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6200,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3179 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R (R Z7256 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1251 u72 72),Z4710,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R (R Z7396 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1401,(R Z4871 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2096 45),Z5751,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2873,(R Z6819 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z900,Z4336,(R (R Z7631 u64 64) u128 128),Z900⟩,⟨(R u93 Z1533 93),Z5479,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z5861,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6925,Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4526 u42 42) u106 106),Z7741,(R u93 Z1077 93)⟩,⟨Z1815,Z5574,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3237,Z7088,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R (R Z7162 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1135,(R (R Z4595 u42 42) u106 106),Z7776,Z1135⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z6456 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z3639,Z7307,Z247⟩,⟨Z1323,(R Z4812 u72 72),Z1323,Z1323⟩,⟨Z1976,Z5677,Z1976,Z1976⟩,⟨Z2779,Z6717,Z2779,Z2779⟩⟩,⟨⟨(R Z538 u15 15),Z3875,Z7516,(R Z538 u15 15)⟩,⟨Z1440,Z5421,Z1440,Z1440⟩,⟨Z2224,Z5787,Z2224,Z2224⟩,⟨Z2942,(R (R Z6847 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4395 u42 42) u106 106),(R Z7664 u24 24),(R Z958 u20 20)⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨Z2472,Z6004,Z2472,Z2472⟩,⟨Z3067,(R Z6978 u24 24),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7209,(R u1 Z45 1)⟩,⟨Z1167,(R (R Z4656 u42 42) u106 106),(R (R Z7811 u64 64) u128 128),Z1167⟩,⟨Z1857,(R (R Z5618 u42 42) u106 106),Z1857,Z1857⟩,⟨Z2662,Z6520,Z2662,Z2662⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3691,(R Z7334 u24 24),(R (R Z299 u72 72) u78 78)⟩,⟨Z1350,(R Z4834 u72 72),Z1350,Z1350⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨Z2815,(R (R Z6747 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z580 12),(R Z4003 u72 72),Z7548,(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),Z5439,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2259,Z5810,Z2259,Z2259⟩,⟨Z2994,(R (R Z6877 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1020 84),Z4452,(R (R Z7696 u64 64) u128 128),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5529,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6124 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3101 u128 128),Z7007,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R (R (R Z7237 u24 24) u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1199,Z4682,(R (R Z7848 u64 64) u128 128),Z1199⟩,⟨(R u109 Z1905 109),Z5641,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6580,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3764,Z7363,Z357⟩,⟨Z1380,(R Z4854 u72 72),Z1380,Z1380⟩,⟨(R u103 Z2057 103),Z5724,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2841,Z6769,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4042 u72 72),Z7584,(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5463,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2300 45),(R (R Z5847 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,Z6907,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1036 84),Z4499,Z7718,(R u84 Z1036 84)⟩,⟨(R Z1762 u106 106),Z5555,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),Z6224,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3201,(R (R Z7036 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R (R Z7264 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u29 Z1267 29),Z4720,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1948,Z5659,Z1948,Z1948⟩,⟨Z2755,(R (R Z6652 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z452 65),Z3827,Z7491,(R u65 Z452 65)⟩,⟨Z1407,(R Z4875 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2128 109),Z5757,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2882,(R Z6823 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R Z907 u20 20),Z4346,(R Z7635 u24 24),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z5490 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5865,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3044,(R Z6947 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z1101,Z4534,Z7746,Z1101⟩,⟨Z1821,Z5578,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6360,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7093,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3320,Z7120,(R u1 Z8 1)⟩,⟨(R Z1119 u24 24),Z4555,Z7754,(R Z1119 u24 24)⟩,⟨Z1826,Z5584,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3613,Z7272,(R Z164 u20 20)⟩,⟨(R u93 Z1292 93),Z4732,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,(R (R Z5665 u42 42) u106 106),Z1962,Z1962⟩,⟨Z2768,Z6680,Z2768,Z2768⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3847,(R Z7501 u24 24),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1412,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1412,Z1412⟩,⟨Z2197,(R (R Z5770 u42 42) u106 106),Z2197,Z2197⟩,⟨(R Z2890 u128 128),Z6832,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4360,(R Z7644 u24 24),(R u84 Z923 84)⟩,⟨(R u29 Z1568 29),Z5495,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5870,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3049,Z6953,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,Z7180,(R u65 Z34 65)⟩,⟨Z1141,Z4606,(R (R Z7786 u64 64) u128 128),Z1141⟩,⟨Z1846,Z5604,Z1846,Z1846⟩,⟨Z2633,(R Z6476 u24 24),Z2633,Z2633⟩⟩,⟨⟨(R u14 Z261 14),Z3647,Z7313,(R u14 Z261 14)⟩,⟨Z1335,(R Z4817 u72 72),Z1335,Z1335⟩,⟨(R u103 Z2010 103),(R (R Z5690 u42 42) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2784,Z6722,Z2784,Z2784⟩⟩,⟨⟨(R u79 Z556 79),Z3880,(R (R Z7521 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u84 Z1448 84),Z5427,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2236 u111 111),(R (R Z5799 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2961,Z6856,Z2961,Z2961⟩⟩,⟨⟨(R u84 Z968 84),Z4426,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u84 Z968 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5512,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z6024,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3081,Z6984,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7219,(R u65 Z66 65)⟩,⟨Z1177,(R (R Z4662 u42 42) u106 106),(R (R Z7822 u64 64) u128 128),Z1177⟩,⟨Z1862,Z5623,Z1862,Z1862⟩,⟨(R u84 Z2667 84),Z6536,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3733,Z7344,(R (R Z322 u15 15) u39 39)⟩,⟨Z1356,(R Z4839 u72 72),Z1356,Z1356⟩,⟨Z2045,Z5708,Z2045,Z2045⟩,⟨Z2822,Z6755,Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4022 u42 42) u72 72) u106 106),(R (R Z7560 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5445,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2274,Z5815,Z2274,Z2274⟩,⟨Z2999,Z6887,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1025 84),Z4468,Z7701,(R u84 Z1025 84)⟩,⟨Z1712,(R (R Z5535 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6180,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7014,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,Z7242,(R u1 Z103 1)⟩,⟨(R u84 Z1232 84),Z4693,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1925,Z5646,Z1925,Z1925⟩,⟨Z2731,(R (R Z6600 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3774,Z7372,(R (R Z377 u16 16) u24 24)⟩,⟨Z1385,(R Z4862 u72 72),Z1385,Z1385⟩,⟨(R u103 Z2064 103),(R (R Z5736 u42 42) u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4316,Z7601,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5471,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2315 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3030,Z6912,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1041 84),Z4506,(R (R Z7731 u64 64) u128 128),(R u84 Z1041 84)⟩,⟨Z1789,(R (R Z5567 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6252,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3208 u128 128),Z7054,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R (R Z7144 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1125,(R (R Z4564 u42 42) u106 106),(R (R Z7765 u64 64) u128 128),Z1125⟩,⟨Z1830,Z5589,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6424,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,Z7279,(R u1 Z195 1)⟩,⟨Z1307,(R Z4802 u72 72),Z1307,Z1307⟩,⟨Z1968,Z5669,Z1968,Z1968⟩,⟨Z2772,(R (R Z6700 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3860,(R Z7506 u24 24),(R (R Z509 u76 76) u106 106)⟩,⟨Z1417,(R Z4898 u72 72),Z1417,Z1417⟩,⟨Z2210,Z5774,Z2210,Z2210⟩,⟨(R u49 Z2908 49),Z6839,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z927,Z4368,(R Z7652 u24 24),Z927⟩,⟨(R u93 Z1583 93),Z5499,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z5968,Z2435,Z2435⟩,⟨Z3054,Z6960,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R (R Z7187 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1145,Z4612,Z7797,Z1145⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨(R Z2650 u20 20),(R (R (R Z6492 u24 24) u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u14 Z267 14),Z3656,Z7318,(R u14 Z267 14)⟩,⟨Z1342,(R Z4824 u72 72),Z1342,Z1342⟩,⟨(R u103 Z2019 103),Z5696,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2789,(R (R Z6730 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u12 Z567 12),Z3884,(R (R Z7530 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u84 Z1457 84),Z5431,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2241 u111 111),Z5803,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2976,(R (R Z6862 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z979,(R (R Z4442 u42 42) u106 106),(R (R (R Z7687 u24 24) u64 64) u128 128),Z979⟩,⟨(R u80 Z1644 80),Z5520,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),Z6060,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3088,Z6992,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7228 u24 24),(R u65 Z70 65)⟩,⟨Z1187,(R (R Z4666 u42 42) u106 106),(R (R Z7832 u64 64) u128 128),Z1187⟩,⟨Z1866,(R (R Z5634 u42 42) u106 106),Z1866,Z1866⟩,⟨Z2671,Z6552,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z340 79),Z3756,Z7348,(R u79 Z340 79)⟩,⟨Z1360,(R Z4845 u72 72),Z1360,Z1360⟩,⟨Z2049,Z5715,Z2049,Z2049⟩,⟨(R u103 Z2829 103),Z6759,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4028 u72 72),(R Z7568 u24 24),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z5451,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5840 u42 42) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3005,Z6899,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4486 u42 42) u106 106),Z7706,(R u84 Z1029 84)⟩,⟨(R Z1737 u42 42),Z5547,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2523 49),Z6191,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7020,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,Z7249,(R u65 Z117 65)⟩,⟨(R u84 Z1240 84),Z4698,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1937,Z5650,Z1937,Z1937⟩,⟨Z2743,Z6620,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R (R Z7387 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1394,(R Z4866 u72 72),Z1394,Z1394⟩,⟨Z2073,Z5744,Z2073,Z2073⟩,⟨Z2869,Z6809,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4332,Z7614,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5476,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z5858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3034,Z6921,Z3034,Z3034⟩⟩,⟨⟨(R u29 Z1057 29),Z4514,Z7735,(R u29 Z1057 29)⟩,⟨(R u103 Z1798 103),(R (R Z5571 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2555 113),Z6268,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3233 u64 64),Z7084,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R (R Z7151 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1132,Z4584,Z7770,Z1132⟩,⟨Z1834,Z5595,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R (R Z7289 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1316,(R Z4809 u72 72),Z1316,Z1316⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨Z2776,Z6713,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z516 12),Z3868,Z7512,(R u12 Z516 12)⟩,⟨(R u12 Z1425 12),(R Z4902 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2218,Z5782,Z2218,Z2218⟩,⟨(R u113 Z2933 113),Z6843,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z936,Z4380,(R Z7660 u24 24),Z936⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5503,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5992,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3061,(R Z6974 u24 24),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z7205,(R u1 Z42 1)⟩,⟨Z1160,(R (R Z4651 u42 42) u106 106),Z7803,Z1160⟩,⟨Z1854,Z5614,Z1854,Z1854⟩,⟨(R Z2654 u20 20),Z6508,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3677,Z7328,(R (R Z295 u72 72) u78 78)⟩,⟨Z1346,(R Z4828 u72 72),Z1346,Z1346⟩,⟨(R (R u103 Z2027 103) u111 111),Z5700,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2802,Z6741,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z574 12),(R Z3992 u72 72),(R (R Z7545 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 Z1470 29),(R (R Z5436 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z5807,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2987,Z6871,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1017 84),Z4449,Z7691,(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5525 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6092,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3098,(R (R Z7000 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7232 u24 24),(R u1 Z89 1)⟩,⟨Z1196,(R (R Z4671 u42 42) u106 106),(R (R Z7842 u64 64) u128 128),Z1196⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨Z2675,(R (R Z6568 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3761,Z7356,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1370,(R Z4849 u72 72),Z1370,Z1370⟩,⟨(R Z2053 u39 39),Z5721,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2833 103),Z6766,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4036 u72 72),Z7579,(R u80 (R u79 Z756 79) 80)⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨(R u45 Z2297 45),(R (R Z5844 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,Z6904,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1033 84),Z4492,(R (R Z7711 u64 64) u128 128),(R u84 Z1033 84)⟩,⟨(R Z1759 u106 106),(R (R Z5552 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),Z6208,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z7257,(R u65 Z127 65)⟩,⟨Z1254,Z4712,Z1254,Z1254⟩,⟨Z1945,Z5654,Z1945,Z1945⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R (R Z7397 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1402,(R Z4872 u72 72),Z1402,Z1402⟩,⟨(R Z2107 u42 42),Z5752,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2876,(R Z6820 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4342 u42 42) u106 106),(R (R Z7632 u64 64) u128 128),(R Z904 u20 20)⟩,⟨(R u93 Z1535 93),Z5480,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z5862,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z6930,Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4527 u42 42) u106 106),Z7742,(R u93 Z1082 93)⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨Z2574,Z6284,Z2574,Z2574⟩,⟨Z3255,Z7089,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R (R Z7166 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1136,(R (R Z4596 u42 42) u106 106),Z7777,Z1136⟩,⟨Z1838,Z5599,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z6460 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3641,(R Z7308 u24 24),(R u14 Z249 14)⟩,⟨Z1327,(R Z4813 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2004 103),Z5678,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2780,Z6718,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z550 79),Z3876,Z7517,(R u79 Z550 79)⟩,⟨(R u84 Z1441 84),Z5422,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2225,Z5788,Z2225,Z2225⟩,⟨Z2946,Z6848,Z2946,Z2946⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4396 u42 42) u106 106),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z959 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5507,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2474 80),Z6008,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3072,(R Z6979 u24 24),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z7211,(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),(R (R Z4658 u42 42) u106 106),(R (R Z7814 u64 64) u128 128),(R Z1169 u24 24)⟩,⟨Z1858,Z5619,Z1858,Z1858⟩,⟨(R u84 Z2663 84),Z6524,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z300,Z3694,(R Z7336 u24 24),Z300⟩,⟨Z1352,(R Z4835 u72 72),Z1352,Z1352⟩,⟨Z2041,Z5704,Z2041,Z2041⟩,⟨(R u103 Z2816 103),Z6748,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4006 u72 72),(R (R Z7551 u64 64) u128 128),(R u12 Z581 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5440,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u12 Z2260 12),Z5811,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2995 u106 106),(R (R Z6880 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u84 Z1021 84),Z4454,Z7697,(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5530,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6140,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3102,(R (R Z7008 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z7238,(R u1 Z99 1)⟩,⟨Z1200,Z4684,(R (R Z7851 u64 64) u128 128),Z1200⟩,⟨(R u109 Z1906 109),Z5642,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z3767,Z7366,Z360⟩,⟨Z1381,(R Z4856 u72 72),Z1381,Z1381⟩,⟨(R u103 Z2058 103),(R (R Z5732 u42 42) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2843,Z6770,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4044 u72 72),(R (R Z7587 u64 64) u128 128),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1504 29),Z5464,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),(R (R Z5848 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,Z6908,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1037 84),Z4500,Z7719,(R u84 Z1037 84)⟩,⟨(R Z1763 u106 106),Z5556,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2531 49),Z6228,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3202,Z7039,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7266,Z141⟩,⟨Z1278,Z4722,Z1278,Z1278⟩,⟨Z1950,Z5660,Z1950,Z1950⟩,⟨Z2757,Z6656,Z2757,Z2757⟩⟩,⟨⟨(R Z455 u77 77),Z3829,Z7492,(R Z455 u77 77)⟩,⟨Z1408,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1408,Z1408⟩,⟨(R Z2133 u106 106),Z5758,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2885,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z908,Z4350,(R Z7636 u24 24),Z908⟩,⟨(R u29 Z1555 29),(R (R Z5491 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5866,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3045,Z6948,Z3045,Z3045⟩⟩,⟨⟨Z1114,Z4538,(R (R Z7747 u64 64) u128 128),Z1114⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6368,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7122,(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),Z4556,Z7757,(R Z1121 u24 24)⟩,⟨Z1827,Z5585,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3614,Z7273,(R u84 Z177 84)⟩,⟨(R u93 Z1293 93),(R Z4799 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨Z2769,(R (R Z6688 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3848,(R Z7502 u24 24),(R (R Z506 u76 76) u78 78)⟩,⟨Z1413,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1413,Z1413⟩,⟨Z2198,(R (R Z5771 u42 42) u106 106),Z2198,Z2198⟩,⟨(R Z2891 u128 128),Z6833,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4362,(R Z7645 u24 24),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),Z5496,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z5871,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3050,Z6955,Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z7181,Z35⟩,⟨Z1142,Z4607,(R (R Z7790 u64 64) u128 128),Z1142⟩,⟨Z1847,Z5605,Z1847,Z1847⟩,⟨Z2639,(R Z6480 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R u14 Z262 14),Z3649,Z7314,(R u14 Z262 14)⟩,⟨Z1336,(R (R (R Z4819 u42 42) u72 72) u106 106),Z1336,Z1336⟩,⟨(R u103 Z2013 103),(R (R Z5691 u42 42) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2785,Z6723,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z557 79),Z3881,Z7522,(R u79 Z557 79)⟩,⟨(R u84 Z1450 84),Z5428,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2237 u111 111),(R (R Z5800 u42 42) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2970 u42 42),Z6857,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u84 Z969 84),Z4434,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u84 Z969 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5514 u42 42) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3082,Z6986,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z7221,(R u65 Z67 65)⟩,⟨Z1181,(R (R Z4663 u42 42) u106 106),(R (R Z7826 u64 64) u128 128),Z1181⟩,⟨Z1863,Z5624,Z1863,Z1863⟩,⟨Z2668,Z6540,Z2668,Z2668⟩⟩,⟨⟨(R Z323 u39 39),Z3735,Z7345,(R Z323 u39 39)⟩,⟨Z1357,(R Z4840 u72 72),Z1357,Z1357⟩,⟨Z2046,(R (R Z5710 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u103 Z2823 103),Z6756,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4023 u42 42) u72 72) u106 106),(R (R Z7565 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5447 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2276,Z5816,Z2276,Z2276⟩,⟨Z3000,(R Z6889 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1026 84),Z4470,Z7703,(R u84 Z1026 84)⟩,⟨(R Z1733 u42 42),Z5541,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2519 113),Z6184,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7245,(R u1 Z104 1)⟩,⟨(R u84 Z1234 84),Z4694,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1928,Z5647,Z1928,Z1928⟩,⟨Z2734,Z6608,Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3793,(R (R Z7376 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1389,(R Z4863 u72 72),Z1389,Z1389⟩,⟨Z2067,(R (R Z5737 u42 42) u106 106),Z2067,Z2067⟩,⟨(R (R Z2865 u24 24) u64 64),Z6795,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4318,(R (R Z7604 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5472,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z5853,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3031,Z6915,Z3031,Z3031⟩⟩,⟨⟨Z1042,Z4508,(R (R Z7732 u64 64) u128 128),Z1042⟩,⟨(R Z1791 u39 39),(R (R Z5568 u42 42) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6256,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,(R (R Z7067 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,Z7145,(R u65 Z22 65)⟩,⟨Z1127,Z4568,(R (R Z7767 u64 64) u128 128),Z1127⟩,⟨Z1831,(R (R Z5591 u42 42) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7280,(R u65 Z221 65)⟩,⟨Z1309,(R Z4803 u72 72),Z1309,Z1309⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨Z2773,Z6704,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3861,(R Z7508 u24 24),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1419 12),(R Z4899 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z928,Z4372,(R Z7653 u24 24),Z928⟩,⟨(R u93 Z1590 93),Z5500,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),Z5980,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3055,(R (R Z6970 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,Z7202,(R u1 Z39 1)⟩,⟨Z1146,Z4616,Z7798,Z1146⟩,⟨Z1851,(R (R Z5610 u42 42) u106 106),Z1851,Z1851⟩,⟨(R Z2651 u20 20),Z6496,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z283,Z3666,(R (R Z7319 u64 64) u128 128),Z283⟩,⟨Z1343,(R Z4825 u72 72),Z1343,Z1343⟩,⟨(R u103 Z2022 103),Z5697,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,(R Z6736 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z568 12),Z3885,Z7532,(R u12 Z568 12)⟩,⟨(R Z1462 u76 76),Z5432,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2242,Z5804,Z2242,Z2242⟩,⟨Z2979,Z6863,Z2979,Z2979⟩⟩,⟨⟨Z980,(R (R Z4443 u42 42) u106 106),Z7688,Z980⟩,⟨(R u80 Z1646 80),Z5521,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3092,Z6993,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R Z7229 u24 24),(R u65 Z71 65)⟩,⟨Z1190,(R (R Z4667 u42 42) u106 106),(R (R Z7836 u64 64) u128 128),Z1190⟩,⟨Z1867,(R (R Z5635 u42 42) u106 106),Z1867,Z1867⟩,⟨(R u84 Z2672 84),Z6556,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3758,Z7351,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1364,(R Z4846 u72 72),Z1364,Z1364⟩,⟨Z2050,Z5716,Z2050,Z2050⟩,⟨(R u103 Z2830 103),Z6762,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4030 u72 72),(R Z7570 u24 24),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5841 u42 42) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3006,(R (R Z6900 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4487 u42 42) u106 106),Z7707,(R u84 Z1030 84)⟩,⟨Z1750,Z5548,Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z6192,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7021 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,Z7250,(R u65 Z118 65)⟩,⟨Z1242,Z4701,Z1242,Z1242⟩,⟨Z1939,Z5651,Z1939,Z1939⟩,⟨Z2747,(R (R Z6628 u64 64) u128 128),Z2747,Z2747⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R (R Z7391 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1395,(R Z4867 u72 72),Z1395,Z1395⟩,⟨(R Z2082 u72 72),Z5748,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2870,(R (R Z6817 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4333,(R (R Z7617 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5477,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5859,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3035,Z6923,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1070 93),Z4518,Z7736,(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3234 u64 64),Z7085,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z7152,(R u65 Z26 65)⟩,⟨Z1133,Z4588,Z7771,Z1133⟩,⟨Z1835,Z5596,Z1835,Z1835⟩,⟨(R u113 Z2613 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R (R Z7291 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1321,(R Z4810 u72 72),Z1321,Z1321⟩,⟨Z1974,Z5675,Z1974,Z1974⟩,⟨Z2777,Z6714,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z521 12),Z3873,Z7513,(R u12 Z521 12)⟩,⟨(R u12 Z1429 12),(R Z4903 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2219,Z5783,Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z6845,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z953,Z4386,(R Z7662 u24 24),Z953⟩,⟨(R u93 Z1594 93),Z5504,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5996,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3062,(R Z6975 u24 24),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z7206,(R u1 Z43 1)⟩,⟨Z1161,(R (R Z4652 u42 42) u106 106),Z7806,Z1161⟩,⟨Z1855,Z5615,Z1855,Z1855⟩,⟨Z2659,Z6512,Z2659,Z2659⟩⟩,⟨⟨(R Z296 u72 72),Z3689,(R (R Z7331 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1348,(R Z4829 u72 72),Z1348,Z1348⟩,⟨(R (R u103 Z2028 103) u111 111),Z5701,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2805,Z6742,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z575 12),(R Z3996 u72 72),Z7546,(R u12 Z575 12)⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2251 12),Z5808,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2990,Z6872,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1018 84),Z4450,Z7692,(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5526,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6099 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3099 u128 128),Z7001,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R Z7233 u24 24),(R u1 Z90 1)⟩,⟨Z1197,(R (R Z4672 u42 42) u106 106),(R (R Z7845 u64 64) u128 128),Z1197⟩,⟨(R Z1894 u39 39),Z5639,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),Z6572,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3762,(R (R Z7361 u64 64) u128 128),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1374,(R Z4850 u72 72),Z1374,Z1374⟩,⟨(R Z2055 u39 39),Z5722,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2835,(R Z6767 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4038 u72 72),Z7580,(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1501 29),Z5461,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),(R (R Z5845 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3016,(R Z6905 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R u84 Z1034 84),Z4494,Z7712,(R u84 Z1034 84)⟩,⟨(R Z1760 u106 106),Z5553,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7258,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4716,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,(R (R Z5656 u42 42) u106 106),Z1946,Z1946⟩,⟨Z2752,Z6644,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R Z7489 u24 24),(R u65 Z446 65)⟩,⟨Z1404,(R Z4873 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2121 109),(R (R Z5754 u42 42) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R Z6821 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4343 u42 42) u106 106),(R Z7633 u24 24),(R Z905 u20 20)⟩,⟨(R Z1552 u78 78),(R (R Z5488 u42 42) u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5863,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3042,(R (R Z6931 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1091,(R (R Z4528 u42 42) u106 106),Z7743,Z1091⟩,⟨Z1819,Z5576,Z1819,Z1819⟩,⟨Z2575,Z6288,Z2575,Z2575⟩,⟨(R (R Z3258 u111 111) u128 128),Z7091,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,(R (R Z7172 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1137,Z4598,Z7778,Z1137⟩,⟨Z1840,(R (R Z5601 u42 42) u106 106),Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R Z6464 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z251,Z3642,Z7309,Z251⟩,⟨Z1328,(R Z4814 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2006 103),Z5679,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2781,(R Z6719 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z551 79),Z3877,Z7518,(R u79 Z551 79)⟩,⟨Z1443,(R (R Z5424 u42 42) u106 106),Z1443,Z1443⟩,⟨Z2229,(R (R Z5796 u42 42) u106 106),Z2229,Z2229⟩,⟨Z2947,Z6849,Z2947,Z2947⟩⟩,⟨⟨(R Z960 u20 20),Z4414,(R Z7667 u24 24),(R Z960 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5508,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2476 80),Z6012,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3075 u64 64),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R (R Z7214 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1170 u24 24),(R (R Z4659 u42 42) u106 106),(R (R Z7816 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨Z1859,Z5620,Z1859,Z1859⟩,⟨(R u84 Z2664 84),Z6528,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z303,Z3706,(R Z7337 u24 24),Z303⟩,⟨Z1353,(R Z4836 u72 72),Z1353,Z1353⟩,⟨Z2042,Z5705,Z2042,Z2042⟩,⟨Z2818,(R Z6752 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z585 12),(R Z4012 u72 72),Z7553,(R u12 Z585 12)⟩,⟨(R u93 Z1484 93),Z5441,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2261 12),Z5812,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2996 u106 106),(R (R Z6882 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u84 Z1022 84),Z4456,Z7698,(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6144,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3103 u128 128),Z7009,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7239,(R u1 Z100 1)⟩,⟨(R u84 Z1228 84),Z4686,(R (R Z7852 u64 64) u128 128),(R u84 Z1228 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5643,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z3769,(R (R Z7369 u64 64) u128 128),Z366⟩,⟨Z1382,(R Z4857 u72 72),Z1382,Z1382⟩,⟨(R u103 Z2059 103),(R (R Z5733 u42 42) u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2846,Z6771,Z2846,Z2846⟩⟩,⟨⟨Z830,(R Z4046 u72 72),Z7589,Z830⟩,⟨(R u29 Z1505 29),(R (R Z5466 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),(R (R Z5849 u42 42) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3026,Z6909,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1038 84),Z4502,(R (R Z7722 u64 64) u128 128),(R u84 Z1038 84)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3205 u128 128),(R Z7041 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3594,Z7267,(R u12 Z146 12)⟩,⟨(R u93 Z1281 93),Z4724,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5661,Z1956,Z1956⟩,⟨Z2762,Z6668,Z2762,Z2762⟩⟩,⟨⟨Z459,Z3830,Z7494,Z459⟩,⟨Z1409,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1409,Z1409⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨(R Z2887 u128 128),Z6829,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4354,(R Z7638 u24 24),(R u84 Z920 84)⟩,⟨(R u29 Z1557 29),(R (R Z5492 u42 42) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z5867,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3046,Z6949,Z3046,Z3046⟩⟩,⟨⟨(R Z1116 u24 24),Z4542,Z7748,(R Z1116 u24 24)⟩,⟨Z1823,Z5580,Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z6380,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3263 u111 111),(R Z7110 u24 24),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R (R Z7127 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1122,(R (R Z4562 u42 42) u106 106),(R (R Z7758 u64 64) u128 128),Z1122⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3615,(R (R Z7277 u64 64) u128 128),(R u84 Z183 84)⟩,⟨(R u93 Z1299 93),(R Z4800 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,Z5667,Z1966,Z1966⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3854,(R Z7503 u24 24),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1414,(R Z4895 u72 72),Z1414,Z1414⟩,⟨Z2199,(R (R Z5772 u42 42) u106 106),Z2199,Z2199⟩,⟨(R Z2892 u128 128),Z6837,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4364,(R Z7646 u24 24),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),Z5497,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z5872,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3051,Z6957,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,Z7182,(R u1 Z36 1)⟩,⟨Z1143,Z4608,(R (R Z7795 u64 64) u128 128),Z1143⟩,⟨Z1848,Z5606,Z1848,Z1848⟩,⟨Z2645,(R Z6484 u24 24),Z2645,Z2645⟩⟩,⟨⟨Z263,Z3651,Z7316,Z263⟩,⟨Z1337,(R Z4822 u72 72),Z1337,Z1337⟩,⟨(R u103 Z2015 103),(R (R Z5692 u42 42) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2786,Z6725,Z2786,Z2786⟩⟩,⟨⟨Z558,Z3882,Z7524,Z558⟩,⟨Z1452,Z5429,Z1452,Z1452⟩,⟨(R Z2238 u111 111),(R (R Z5801 u42 42) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2971 u42 42),Z6860,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u84 Z970 84),Z4436,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u84 Z970 84)⟩,⟨(R u80 Z1638 80),Z5515,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2495 49),Z6035,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3086,Z6987,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R (R Z7226 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1184,(R (R Z4664 u42 42) u106 106),(R (R Z7829 u64 64) u128 128),Z1184⟩,⟨Z1864,(R (R Z5632 u42 42) u106 106),Z1864,Z1864⟩,⟨(R u84 Z2669 84),Z6544,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3739,Z7346,(R (R Z324 u15 15) u39 39)⟩,⟨Z1358,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1358,Z1358⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨(R u103 Z2827 103),Z6757,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4024 u42 42) u72 72) u106 106),(R (R Z7566 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2285,(R (R Z5838 u42 42) u106 106),Z2285,Z2285⟩,⟨Z3002,Z6890,Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1027 84),Z4476,(R (R Z7704 u64 64) u128 128),(R u84 Z1027 84)⟩,⟨Z1735,(R (R Z5544 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R Z6187 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7016,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,(R (R Z7247 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1236,Z4695,Z1236,Z1236⟩,⟨Z1935,Z5648,Z1935,Z1935⟩,⟨Z2736,Z6612,Z2736,Z2736⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3794,(R (R Z7382 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1390,(R Z4864 u72 72),Z1390,Z1390⟩,⟨Z2068,Z5740,Z2068,Z2068⟩,⟨(R (R Z2866 u24 24) u64 64),Z6799,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R (R Z7611 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5474 u42 42) u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2322 109),Z5855,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3032,(R (R Z6916 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u29 Z1044 29),Z4510,Z7733,(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),(R (R Z5569 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),Z6260,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,Z7082,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z7146,(R u65 Z23 65)⟩,⟨Z1128,Z4576,(R (R Z7768 u64 64) u128 128),Z1128⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R (R Z7282 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1310,(R Z4804 u72 72),Z1310,Z1310⟩,⟨Z1971,Z5671,Z1971,Z1971⟩,⟨Z2774,(R (R Z6708 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z512,Z3864,(R Z7509 u24 24),Z512⟩,⟨Z1420,(R Z4900 u72 72),Z1420,Z1420⟩,⟨Z2214,Z5778,Z2214,Z2214⟩,⟨(R u113 Z2927 113),Z6841,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z929,Z4374,(R Z7654 u24 24),Z929⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5501,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2457 u16 16),(R Z5984 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3056,(R Z6971 u24 24),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R Z7203 u24 24),(R u1 Z40 1)⟩,⟨Z1147,Z4618,Z7799,Z1147⟩,⟨Z1852,Z5612,Z1852,Z1852⟩,⟨(R Z2652 u20 20),Z6500,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z292,Z3672,Z7321,Z292⟩,⟨Z1344,(R Z4826 u72 72),Z1344,Z1344⟩,⟨(R (R u103 Z2024 103) u111 111),Z5698,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2794,Z6737,Z2794,Z2794⟩⟩,⟨⟨(R u12 Z569 12),Z3886,Z7533,(R u12 Z569 12)⟩,⟨(R u29 Z1468 29),Z5433,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z5805,Z2247,Z2247⟩,⟨Z2983,(R (R Z6868 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z988,(R (R Z4444 u42 42) u106 106),Z7689,Z988⟩,⟨(R u80 Z1649 80),Z5522,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2508 113),Z6072,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3093,Z6994,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R Z7230 u24 24),Z87⟩,⟨Z1193,(R (R Z4668 u42 42) u106 106),(R (R Z7839 u64 64) u128 128),Z1193⟩,⟨Z1869,(R (R Z5636 u42 42) u106 106),Z1869,Z1869⟩,⟨(R u84 Z2673 84),Z6560,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u103 Z342 103),Z3759,(R (R Z7352 u64 64) u128 128),(R u103 Z342 103)⟩,⟨Z1368,(R Z4847 u72 72),Z1368,Z1368⟩,⟨(R Z2051 u39 39),(R (R Z5718 u42 42) u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2831,(R (R Z6763 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4032 u72 72),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1497 93),Z5455,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2293 u76 76),(R (R Z5842 u42 42) u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3009,Z6901,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4488 u42 42) u106 106),Z7709,(R u84 Z1031 84)⟩,⟨Z1751,Z5549,Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3158,Z7022,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z7251,(R u65 Z125 65)⟩,⟨(R u84 Z1245 84),Z4703,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1940,Z5652,Z1940,Z1940⟩,⟨Z2748,Z6632,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7394 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1396,(R (R (R Z4869 u42 42) u72 72) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2095 45),Z5749,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2872,(R Z6818 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z883,Z4334,(R (R Z7626 u64 64) u128 128),Z883⟩,⟨(R u93 Z1531 93),Z5478,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3037,Z6924,Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1076 93),Z4520,(R (R Z7740 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),Z5573,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),Z6276,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3235 u64 64),Z7086,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R (R Z7157 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1134,(R (R Z4594 u42 42) u106 106),(R (R Z7775 u64 64) u128 128),Z1134⟩,⟨Z1836,Z5597,Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z6452 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3635,(R (R Z7292 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1322,(R Z4811 u72 72),Z1322,Z1322⟩,⟨Z1975,Z5676,Z1975,Z1975⟩,⟨Z2778,Z6715,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z522 12),Z3874,Z7515,(R u12 Z522 12)⟩,⟨(R u12 Z1432 12),Z5419,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2223,Z5785,Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z6846,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z954,Z4388,(R Z7663 u24 24),Z954⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5505,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6000,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3066,(R Z6976 u24 24),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z7208,(R u1 Z44 1)⟩,⟨Z1165,(R (R Z4655 u42 42) u106 106),(R (R Z7807 u64 64) u128 128),Z1165⟩,⟨Z1856,Z5616,Z1856,Z1856⟩,⟨(R u84 Z2661 84),Z6516,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3690,(R Z7332 u24 24),(R (R Z297 u72 72) u78 78)⟩,⟨Z1349,(R (R (R Z4831 u42 42) u72 72) u106 106),Z1349,Z1349⟩,⟨(R (R u103 Z2029 103) u111 111),Z5702,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2810 u39 39),Z6746,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z579 12),(R Z3998 u72 72),Z7547,(R u12 Z579 12)⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2252 12),Z5809,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2993 u106 106),(R (R Z6873 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u84 Z1019 84),Z4451,Z7693,(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5527,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3100 u128 128),Z7002,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7235 u24 24),(R u1 Z91 1)⟩,⟨Z1198,Z4680,(R (R Z7847 u64 64) u128 128),Z1198⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5640,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6576,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3763,Z7362,Z354⟩,⟨Z1375,(R (R (R Z4852 u42 42) u72 72) u106 106),Z1375,Z1375⟩,⟨Z2056,Z5723,Z2056,Z2056⟩,⟨Z2840,Z6768,Z2840,Z2840⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4040 u72 72),Z7582,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),(R (R Z5846 u42 42) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3017,Z6906,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1035 84),Z4498,(R (R Z7717 u64 64) u128 128),(R u84 Z1035 84)⟩,⟨Z1761,Z5554,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6220,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3183,(R (R Z7035 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7259,(R u65 Z129 65)⟩,⟨(R u29 Z1266 29),Z4718,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1947,Z5657,Z1947,Z1947⟩,⟨Z2754,Z6648,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3826,Z7490,(R u65 Z447 65)⟩,⟨Z1406,(R Z4874 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5756,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,(R Z6822 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4344 u42 42) u106 106),(R Z7634 u24 24),(R Z906 u20 20)⟩,⟨Z1553,(R (R Z5489 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z5864,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,Z6946,Z3043,Z3043⟩⟩,⟨⟨Z1095,Z4530,Z7745,Z1095⟩,⟨Z1820,Z5577,Z1820,Z1820⟩,⟨(R u49 Z2576 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3259 u128 128),Z7092,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R Z7176 u24 24),(R u65 Z31 65)⟩,⟨Z1139,Z4602,(R (R Z7781 u64 64) u128 128),Z1139⟩,⟨Z1844,Z5602,Z1844,Z1844⟩,⟨Z2626,(R Z6468 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z255 14),Z3644,Z7310,(R u14 Z255 14)⟩,⟨Z1330,(R Z4815 u72 72),Z1330,Z1330⟩,⟨(R u103 Z2007 103),(R (R Z5688 u42 42) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2782,Z6720,Z2782,Z2782⟩⟩,⟨⟨Z554,Z3878,Z7519,Z554⟩,⟨(R u84 Z1444 84),Z5425,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2230,(R (R Z5797 u42 42) u106 106),Z2230,Z2230⟩,⟨Z2950,Z6850,Z2950,Z2950⟩⟩,⟨⟨Z962,Z4416,(R Z7668 u24 24),Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5509,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2479 80),Z6016,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3077 u64 64),Z6982,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,(R Z7215 u24 24),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),(R (R Z4660 u42 42) u106 106),(R (R Z7817 u64 64) u128 128),(R Z1172 u24 24)⟩,⟨Z1860,Z5621,Z1860,Z1860⟩,⟨Z2665,(R (R Z6531 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z306,Z3716,(R (R (R Z7342 u24 24) u64 64) u128 128),Z306⟩,⟨Z1354,(R Z4837 u72 72),Z1354,Z1354⟩,⟨Z2043,Z5706,Z2043,Z2043⟩,⟨(R u103 Z2819 103),Z6753,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4015 u72 72),Z7555,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5442,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2262 12),Z5813,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2997 u106 106),(R (R Z6883 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u84 Z1023 84),Z4458,Z7699,(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3104 u128 128),Z7010,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,Z7240,(R u1 Z101 1)⟩,⟨Z1229,Z4690,Z1229,Z1229⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5644,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3771,Z7370,(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,(R Z4859 u72 72),Z1383,Z1383⟩,⟨(R u103 Z2061 103),(R (R Z5734 u42 42) u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,Z6772,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4048 u72 72),(R (R Z7596 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5469,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5850 u42 42) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3028,Z6910,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1039 84),Z4503,(R (R Z7726 u64 64) u128 128),(R u84 Z1039 84)⟩,⟨(R Z1786 u39 39),Z5558,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6244,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3206 u128 128),Z7045,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3595,Z7269,(R u12 Z152 12)⟩,⟨(R u93 Z1286 93),Z4726,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨Z2763,(R (R Z6672 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3832,Z7495,(R u14 (R u12 Z460 12) 14)⟩,⟨Z1410,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1410,Z1410⟩,⟨Z2193,Z5760,Z2193,Z2193⟩,⟨(R Z2888 u128 128),Z6830,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4356,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),(R (R Z5493 u42 42) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z5868,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,Z6950,Z3047,Z3047⟩⟩,⟨⟨(R Z1117 u24 24),Z4546,Z7749,(R Z1117 u24 24)⟩,⟨Z1824,Z5582,Z1824,Z1824⟩,⟨(R u49 Z2586 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3317,(R Z7111 u24 24),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39041 ok39041)
