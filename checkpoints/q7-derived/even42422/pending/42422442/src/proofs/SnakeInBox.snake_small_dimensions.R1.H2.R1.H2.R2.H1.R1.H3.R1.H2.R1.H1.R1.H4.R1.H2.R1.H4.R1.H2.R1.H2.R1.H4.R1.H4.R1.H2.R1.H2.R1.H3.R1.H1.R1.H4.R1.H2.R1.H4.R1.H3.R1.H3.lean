import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s23115 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 94564442800156) (lf 548875) (lf 548875)) (node (lf 131403384971431) (lf 954863182198341686) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804653068439) (lf 1071938082557001748) (lf 135804653068439) (lf 135804653068439)) (lf 14093884496544902398014)) (node (node (lf 42333143932939) (lf 7379481348182792060968) (lf 42333143932939) (lf 42333143932939)) (node (lf 532535) (lf 112156629123148) (lf 532535) (lf 532535)) (node (lf 1990887) (lf 1153040263003439142) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 14429905047) (lf 819749694476828716) (lf 14429905047) (lf 14429905047)) (node (lf 125358554316932) (lf 1130522263792844822) (lf 125358554316932) (lf 125358554316932)) (lf 68726792478765) (lf 3473789)) (node (node (lf 22542605918217) (lf 900815588220796974) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 8781316786604770230280) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549861) (lf 900819991971561526))) (node (node (node (lf 1409392645) (lf 954862082686615580) (lf 1409392645) (lf 1409392645)) (node (lf 3288703017) (lf 1135007169977630774) (lf 3288703017) (lf 3288703017)) (node (lf 6510288969) (lf 140747555078166) (lf 6510288969) (lf 6510288969)) (lf 3449251)) (node (node (lf 1215997189164187654) (lf 9371765736944066543656) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564843) (lf 138546787385422) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 140751447654448) (lf 16443613413) (lf 16443613413)) (lf 3424597)) (node (node (lf 1826967) (lf 7822320301741961707564) (lf 1826967) (lf 1826967)) (node (lf 48933703852103) (lf 1130534359494672422) (lf 48933703852103) (lf 48933703852103)) (lf 1067481769849749676) (lf 10939269148)) (node (node (lf 57727649128457) (lf 7896161322331974303790) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223439) (lf 140746615554056) (lf 6510223439) (lf 6510223439)) (lf 16577880279) (lf 117653516083264))) (node (node (node (lf 1543626759) (lf 117653516058652) (lf 1543626759) (lf 1543626759)) (node (lf 3557072917) (lf 112156629106752) (lf 3557072917) (lf 3557072917)) (node (lf 1827019) (lf 936838887815643172) (lf 1827019) (lf 1827019)) (lf 3424537)) (node (node (lf 1155209) (lf 954855485617061928) (lf 1155209) (lf 1155209)) (node (lf 8389107741) (lf 1130533257969762312) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 1153051260267364422) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 125905692598437) (lf 963864884700430380) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512009) (lf 1130533262130511942) (lf 13490512009) (lf 13490512009)) (lf 139654017630382) (lf 92369916117032)) (node (node (lf 15772000427) (lf 9297978767246163886132) (lf 15772000427) (lf 15772000427)) (node (lf 1089988771796639890) (lf 936825693676109836) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17249001689) (lf 116553870327875))) (node (node (node (lf 1122313) (lf 117654187327516) (lf 1122313) (lf 1122313)) (node (lf 7986405399) (lf 139646433230912) (lf 7986405399) (lf 7986405399)) (node (lf 17114587351) (lf 9076734923155465437220) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 5704491029) (lf 7527055302971760164908) (lf 5704491029) (lf 5704491029)) (node (lf 17114325167) (lf 1130531059349127182) (lf 17114325167) (lf 17114325167)) (node (lf 15638257833) (lf 1153052362329145452) (lf 15638257833) (lf 15638257833)) (lf 3195253)) (node (node (lf 88859811120682653817520134) (lf 819750793988456494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1130534363923857512) (lf 1679437) (lf 1679437)) (lf 7986913395) (lf 819750800632234030)) (node (node (lf 846771849111306380) (lf 9371864822732938641460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 8781388847497343172622) (lf 1761367) (lf 1761367)) (lf 2072827) (lf 819747494782369820)))) (node (node (node (node (lf 1204357) (lf 819750793317302300) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 1144014369366474806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 1153030366190682132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099734106302)) (node (node (lf 9887797112474035109892) (lf 810740296198815784) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 532521) (lf 9371900864724097204300) (lf 532521) (lf 532521)) (node (lf 1089999768121016482) (lf 936857579513495600) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3260743)) (node (node (lf 188425) (lf 7896026213243641315372) (lf 188425) (lf 188425)) (node (lf 47834057990151) (lf 1130538756467507222) (lf 47834057990151) (lf 47834057990151)) (lf 8389500973) (lf 3383707)) (node (node (lf 57727649128487) (lf 9371846805035894243374) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 738665108900970504) (lf 61028331806735) (lf 61028331806735)) (lf 16443547829) (lf 100066497658934))) (node (node (node (lf 11074084997) (lf 1144013269854748700) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 9371909859828724056118) (lf 3691421747) (lf 3691421747)) (node (lf 14564368585) (lf 1153035863883120662) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 1171595) (lf 954855485616947240) (lf 1171595) (lf 1171595)) (node (lf 2056363) (lf 9371909876321398472788) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 1108015258624950320) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 319523) (lf 7896125292435443646508) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 138001997414448) (lf 48933166964745) (lf 48933166964745)) (lf 8523735119) (lf 117653516083228)) (node (node (lf 128104447402121) (lf 963865984212058158) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 8781623031379431981064) (lf 6510223433) (lf 6510223433)) (lf 17114783927) (lf 138546787147840))) (node (node (node (lf 4764917767) (lf 109956397858844) (lf 4764917767) (lf 4764917767)) (node (lf 103915996881045) (lf 117653516173376) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 1098968476816900132) (lf 2056395) (lf 2056395)) (lf 3473693)) (node (node (lf 114358739894408) (lf 7896161319033439420456) (lf 114358739894408) (lf 114358739894408)) (node (lf 138551150149804) (lf 1130485979237498892) (lf 138551150149804) (lf 138551150149804)) (node (lf 16577847527) (lf 9076861048134287851600) (lf 16577847527) (lf 16577847527)) (lf 3309923)) (node (node (lf 125906229502117) (lf 1144008871808598060) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125705) (lf 1130522267685158992) (lf 119310502125705) (lf 119310502125705)) (lf 7449976881) (lf 92365419733032)) (node (node (lf 8633859947400709554314) (lf 98961281515572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486623764) (lf 1153035863212032012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16443580633) (lf 138546787237955))) (node (node (node (lf 13490004103) (lf 139646433230876) (lf 13490004103) (lf 13490004103)) (node (lf 135801968418967) (lf 963880277192065096) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457315920) (lf 8781695104366632828964) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359023)) (node (node (lf 117110136283269) (lf 783720899605282860) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 1130485979774369812) (lf 614467) (lf 614467)) (lf 1049465172316979368) (lf 3162487)) (node (node (lf 127005338443943) (lf 7822239238048180518958) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495239061920104460) (lf 1130537662727225452) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16577896691) (lf 819754099167117364)) (node (node (lf 8707709974640019669132) (lf 1135006070466002996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254295) (lf 1153040261392826382) (lf 65426915254295) (lf 65426915254295)) (lf 1711436586065756268) (lf 92365419511836)))) (node (node (node (node (lf 1335431) (lf 963865983540641820) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 918834384776822838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 9076861015148939018260) (lf 1777753) (lf 1777753)) (lf 17249067261)) (node (node (lf 112711552835723) (lf 9297969753449839362088) (lf 112711552835723) (lf 112711552835723)) (node (lf 1007679) (lf 1144026463994642508) (lf 1007679) (lf 1007679)) (node (lf 7047258149) (lf 1107994367903711280) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 729109) (lf 900814488306450476) (lf 729109) (lf 729109)) (node (lf 98531217821735768159698950) (lf 1130533259848810532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104127639757) (lf 3506559)) (node (node (lf 3288670245) (lf 918829987938271278) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465358) (lf 747672308155727880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134705544077493) (lf 1144014371850010678))) (node (node (node (lf 1155205) (lf 963870381587218460) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 109956397858880) (lf 12148170899) (lf 12148170899)) (node (lf 778267) (lf 9076870023447705403414) (lf 778267) (lf 778267)) (lf 3326217)) (node (node (lf 1433743) (lf 1144006672785080360) (lf 1433743) (lf 1433743)) (node (lf 4362575917) (lf 1135024762163822678) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 8560226107782356140102) (lf 7047274567) (lf 7047274567)) (lf 3490139)) (node (node (lf 1466531) (lf 954857684640317484) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 138004547862576) (lf 57729796874249) (lf 57729796874249)) (lf 69826438291535) (lf 139646432993308)) (node (node (lf 1044928033423917192) (lf 9372080992216517935150) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7718232147) (lf 1153051256106614792) (lf 7718232147) (lf 7718232147)) (lf 140204310421687) (lf 963880282359513160))) (node (node (node (lf 11208302727) (lf 1135019264605519900) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574692) (lf 963886874261880896) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 7969885242734605287460) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 14161191059) (lf 9298122875837170237480) (lf 14161191059) (lf 14161191059)) (node (lf 8523358271) (lf 1130533258238197772) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 9076861052532334362712) (lf 16577781927) (lf 16577781927)) (lf 3342697)) (node (node (lf 8412526040113556504708) (lf 7379508373079091216430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 1130538760359821392) (lf 14027399305) (lf 14027399305)) (lf 7315726417) (lf 819749701120606252)) (node (node (lf 59926672416781) (lf 1135006070465888308) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916693) (lf 6051198666989325418510) (lf 14295916693) (lf 14295916693)) (lf 140753999134936) (lf 1144030862041055299))) (node (node (node (lf 900812293645844612) (lf 7527046293573482151976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1107989974220161190) (lf 7896161336625625464904) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942181) (lf 9076861023945032040484) (lf 942181) (lf 942181)) (lf 3440955)) (node (node (lf 954862087049461892) (lf 810742495222071340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13758963845) (lf 1130522263658627092) (lf 13758963845) (lf 13758963845)) (lf 15906726059) (lf 3342711)) (node (node (lf 100617059360903) (lf 9371765740242601426990) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906480331) (lf 140754334613612) (lf 15906480331) (lf 15906480331)) (lf 9224480056519836713138) (lf 954862082686738484)) (node (node (lf 61026184060967) (lf 9298122882434240004148) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151174) (lf 6125057704176870785044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513900345131228) (lf 810742494416699420)))) (node (node (node (node (lf 1089541) (lf 819754091852234780) (lf 1089541) (lf 1089541)) (node (lf 35737416622121) (lf 9298077847537477845046) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288983) (lf 7674584207470803320854) (lf 6510288983) (lf 6510288983)) (lf 3195139)) (node (node (lf 112711552835717) (lf 7527091329569755938856) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 1135023662652096590) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 1062963868517138480) (lf 15906709733) (lf 15906709733)) (lf 3457359)) (node (node (lf 1279038238836817932) (lf 963864884029161516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 126457260597382) (lf 1130517866820010022) (lf 126457260597382) (lf 126457260597382)) (lf 139104127590573) (lf 98966985670684)) (node (node (lf 7046766629) (lf 963865983540903982) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412365) (lf 891787497708060680) (lf 53331750412365) (lf 53331750412365)) (lf 69826975031351) (lf 112155286855744))) (node (node (node (lf 1105927) (lf 109955995140124) (lf 1105927) (lf 1105927)) (node (lf 16308920467) (lf 1144024264971190336) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 7969741127546529169444) (lf 1810643) (lf 1810643)) (lf 3162383)) (node (node (lf 14026924173) (lf 918826688195428392) (lf 14026924173) (lf 14026924173)) (node (lf 4094074909) (lf 1130512367248523272) (lf 4094074909) (lf 4094074909)) (node (lf 7449927719) (lf 1153035867104346182) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 88255274378863047984037892) (lf 1144008871808450604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098593320968) (lf 17181925424) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 139654017663206) (lf 819747502097350696)) (node (node (lf 1400875) (lf 819754093462863924) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 7674584201973245181964) (lf 14295916691) (lf 14295916691)) (lf 17249001717) (lf 1144024267454660680))) (node (node (node (lf 13355835527) (lf 6443089948) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675319459988) (lf 117654187327552) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8523620447) (lf 8560226089090658467876) (lf 8523620447) (lf 8523620447)) (lf 3211559)) (node (node (lf 1220629) (lf 9372080988917983051816) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 1130485979371716622) (lf 12819292335) (lf 12819292335)) (node (lf 7047258185) (lf 9076861061328427384936) (lf 7047258185) (lf 7047258185)) (lf 3408241)) (node (node (lf 56628540203047) (lf 7896017207143898185774) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 1130534362850115672) (lf 128107668906121) (lf 128107668906121)) (lf 1657385143260479568) (lf 94564442800163)) (node (node (lf 130303739125925) (lf 918833285265195060) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443482325) (lf 7305649321597894688782) (lf 16443482325) (lf 16443482325)) (lf 1024123) (lf 1144052852273938499))) (node (node (node (lf 11476787339) (lf 9297933724652820332584) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1135017065582428232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1062940778772693030) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 12282159251) (lf 7896017206044386557996) (lf 12282159251) (lf 12282159251)) (node (lf 15369609349) (lf 140754333892628) (lf 15369609349) (lf 15369609349)) (lf 1941613) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 963865983540789294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027432077) (lf 140754334679156) (lf 14027432077) (lf 14027432077)) (lf 13724904574675183108148) (lf 98962489499700)) (node (node (lf 61026049777679) (lf 9372080995515052818484) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038389123694614) (lf 8560027921910960783380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9335178535360133824700) (lf 918828887084204060))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135001672419213340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 963870381587300406) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 1098959680723877908) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544365527102)) (node (node (lf 24740957888517) (lf 7895990182247599030312) (lf 24740957888517) (lf 24740957888517)) (node (lf 450601) (lf 1135019264605536332) (lf 450601) (lf 450601)) (node (lf 1892515) (lf 1153049059096592422) (lf 1892515) (lf 1892515)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 7527091331768779194412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 1130531059885998102) (lf 1630279) (lf 1630279)) (lf 8389501029) (lf 3506557)) (node (node (lf 57727112241189) (lf 7896107279136445759534) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139599) (lf 1153002877594271752) (lf 44535523139599) (lf 44535523139599)) (lf 16980549845) (lf 918834384642531382))) (node (node (node (lf 2483134469) (lf 963869282075574300) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 1144014369366589494) (lf 4362477613) (lf 4362477613)) (node (lf 119311441764553) (lf 1153030366324899862) (lf 119311441764553) (lf 119311441764553)) (lf 3482023)) (node (node (lf 1216014781350232070) (lf 900812289283194920) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 2056383) (lf 139646433230926) (lf 2056383) (lf 2056383)) (node (lf 1941733) (lf 1044953867785797680) (lf 1941733) (lf 1941733)) (lf 3359063)) (node (node (lf 14966513807) (lf 7896107278036934131756) (lf 14966513807) (lf 14966513807)) (node (lf 57729796874311) (lf 1130537658029604902) (lf 57729796874311) (lf 57729796874311)) (lf 1135037413930401964) (lf 4496818204)) (node (node (lf 7046766601) (lf 954858784957300782) (lf 7046766601) (lf 7046766601)) (node (lf 53331750395977) (lf 1153030365385375752) (lf 53331750395977) (lf 53331750395977)) (lf 16577880247) (lf 10939531328))) (node (node (node (lf 2617368583) (lf 6442975260) (lf 2617368583) (lf 2617368583)) (node (lf 7852171301) (lf 1135019264605519936) (lf 7852171301) (lf 7852171301)) (node (lf 2056415) (lf 972867685371478052) (lf 2056415) (lf 2056415)) (lf 3375389)) (node (node (lf 14026907785) (lf 963862685006020648) (lf 14026907785) (lf 14026907785)) (node (lf 12685058221) (lf 1130534357481406472) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 1153055658313941062) (lf 16577798375) (lf 16577798375)) (lf 3539297)) (node (node (lf 99517145063557) (lf 9298122878036193493036) (lf 99517145063557) (lf 99517145063557)) (node (lf 119311039013063) (lf 1130534361642156102) (lf 119311039013063) (lf 119311039013063)) (lf 1144045712696983726) (lf 954855490918711336)) (node (node (lf 11745452171) (lf 9371765743541136310324) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1153030365653811212) (lf 1744981) (lf 1744981)) (lf 16577798361) (lf 117653516173379))) (node (node (node (lf 4899282953) (lf 1135024762163740700) (lf 4899282953) (lf 4899282953)) (node (lf 65424633258023) (lf 1144052852273938496) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1153035864822644772) (lf 1827031) (lf 1827031)) (lf 3375405)) (node (node (lf 5704687637) (lf 783720898397323308) (lf 5704687637) (lf 5704687637)) (node (lf 2089151) (lf 1130534357884059662) (lf 2089151) (lf 2089151)) (node (lf 128108608430249) (lf 9076897092324469669996) (lf 128108608430249) (lf 128108608430249)) (lf 3228021)) (node (node (lf 88859811120685952352403462) (lf 7379517380278345973806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710733) (lf 1130538761970434152) (lf 59928551710733) (lf 59928551710733)) (lf 7852679251) (lf 95668450885678)) (node (node (lf 1062952877763674276) (lf 954862082686828596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106587207) (lf 9076536752677232869390) (lf 48934106587207) (lf 48934106587207)) (lf 2089211) (lf 92363272028188)))) (node (node (node (node (lf 1335429) (lf 95661806960668) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 900819986267308086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076770979996205891734) (lf 1153035863748902932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099733975230)) (node (node (lf 9887797121270128132100) (lf 7527082322370501181480) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516147) (lf 9298122895628379537484) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 972886377069330480) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 5972877321) (lf 819749696624312364) (lf 5972877321) (lf 5972877321)) (node (lf 98530627489893313900199942) (lf 140754333909014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315497005) (lf 3408255)) (node (node (lf 2751782921) (lf 918829986730311726) (lf 2751782921) (lf 2751782921)) (node (lf 61028197523471) (lf 7674584199774221926408) (lf 61028197523471) (lf 61028197523471)) (lf 16443416757) (lf 100062001127478))) (node (node (node (lf 1122437) (lf 100059853537308) (lf 1122437) (lf 1122437)) (node (lf 3691405331) (lf 1135007169977778230) (lf 3691405331) (lf 3691405331)) (node (lf 119311374647496) (lf 8781623039076013375510) (lf 119311374647496) (lf 119311374647496)) (lf 3178761)) (node (node (lf 11745222795) (lf 963862685005905960) (lf 11745222795) (lf 11745222795)) (node (lf 1126004373065187498) (lf 1135023662652194900) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876133) (lf 140753326932016) (lf 1876133) (lf 1876133)) (lf 3391835)) (node (node (lf 1351843) (lf 918828888426643500) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 138002668585008) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 6442999836)) (node (node (lf 128104447385737) (lf 9298122879135705120814) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432137) (lf 1153040260990173192) (lf 14027432137) (lf 14027432137)) (lf 16577781975) (lf 139648916504640))) (node (node (node (lf 4765048839) (lf 109957605818396) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460773) (lf 6443089984) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126021967398977738) (lf 1107975676205858852) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3490077)) (node (node (lf 82814444134824463330082835) (lf 954855486422417448) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1153051260938453072) (lf 16040911047) (lf 16040911047)) (lf 3178857)) (node (node (lf 125906229436549) (lf 9372080991117006307372) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 1130531063778312272) (lf 128106595147913) (lf 128106595147913)) (lf 7449944145) (lf 1134999476013858856)) (node (node (lf 1417261) (lf 954862082686713908) (lf 1417261) (lf 1417261)) (node (lf 1531287650886656020) (lf 1153040261258608652) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 17248887001) (lf 139646433083459))) (node (node (node (lf 11342520453) (lf 1144052852273938460) (lf 11342520453) (lf 11342520453)) (node (lf 105015642742935) (lf 109957605867592) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818520) (lf 9003056033251550101540) (lf 193520556818520) (lf 193520556818520)) (lf 3457327)) (node (node (lf 98966046916740) (lf 9297942734051098345516) (lf 98966046916740) (lf 98966046916740)) (node (lf 680003) (lf 1130494775867523092) (lf 680003) (lf 680003)) (lf 109412288176133265261412394) (lf 3211639)) (node (node (lf 100616656707719) (lf 7896026214343152943150) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124497688531386380) (lf 1108015258624950299) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662547) (lf 98960341893155)) (node (node (lf 1062952877763625100) (lf 1144013269854961716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426781003847) (lf 1153049057485979662) (lf 65426781003847) (lf 65426781003847)) (lf 1711436586065756220) (lf 1134999473395925020)))) (node (node (node (node (lf 1204363) (lf 95663954444316) (lf 1204363) (lf 1204363)) (node (lf 26941189365801) (lf 7822338321638029361206) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348821) (lf 6125057705276382412822) (lf 53332287348821) (lf 53332287348821)) (lf 17249059068)) (node (node (lf 11610988677) (lf 9371756729744811786280) (lf 11610988677) (lf 11610988677)) (node (lf 417835) (lf 9372081008709192351820) (lf 417835) (lf 417835)) (node (lf 7852630117) (lf 140750776483888) (lf 7852630117) (lf 7852630117)) (lf 3457357)) (node (node (lf 729097) (lf 918828887084367916) (lf 729097) (lf 729097)) (node (lf 127008023060679) (lf 140754334023716) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639725) (lf 3539327)) (node (node (lf 26940786647049) (lf 9298077843139431333934) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929432590) (lf 7969741112153366380552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023543) (lf 109962102112320))) (node (node (node (lf 11074183301) (lf 100062001020956) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 954873077803057216) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 747687701318516772) (lf 680011) (lf 680011)) (lf 3178765)) (node (node (lf 11745222795) (lf 900812289685913640) (lf 11745222795) (lf 11745222795)) (node (lf 4362575901) (lf 9372081014206750490710) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 8707800060372300988486) (lf 7047274535) (lf 7047274535)) (lf 3539291)) (node (node (lf 1351717) (lf 963864884029276204) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 138004682096688) (lf 57730333745161) (lf 57730333745161)) (lf 69826438094895) (lf 774711505823563816)) (node (node (lf 1044928033423917192) (lf 819754092523339828) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438002440724053245970) (lf 1153052355618258952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 140204310323383) (lf 109962102308936))) (node (node (node (lf 13355786375) (lf 1144026463994478620) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319574676) (lf 116554675683392) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826911) (lf 8560181053094384680996) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 12013723795) (lf 9371909852132142661672) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 1130534357749841932) (lf 4228309039) (lf 4228309039)) (node (lf 15503777959) (lf 1153051261475323992) (lf 15503777959) (lf 15503777959)) (lf 3457387)) (node (node (lf 1368103) (lf 7527082325669036064814) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 140754334384208) (lf 15638143177) (lf 15638143177)) (lf 7315726385) (lf 94562295316515)) (node (node (lf 59926403915789) (lf 1144013269854847028) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443449557) (lf 6051207674188580175886) (lf 16443449557) (lf 16443449557)) (lf 135256306680024) (lf 117654187327555))) (node (node (node (lf 1138699) (lf 7822194198753371848744) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161174) (lf 9371900862525073948744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 936839987327270950) (lf 942183) (lf 942183)) (lf 3522875)) (node (node (lf 116560313360516) (lf 7527082324569524437036) (lf 116560313360516) (lf 116560313360516)) (node (lf 14295834757) (lf 1130531059751780372) (lf 14295834757) (lf 14295834757)) (lf 16040943819) (lf 3449251)) (node (node (lf 127005875364007) (lf 918829986595995694) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980237) (lf 1130537662861443182) (lf 13758980237) (lf 13758980237)) (lf 2007157) (lf 963869282075574307)) (node (node (lf 61026184060943) (lf 9371909858729212428340) (lf 61026184060943) (lf 61026184060943)) (node (lf 103366625961301253300994070) (lf 738671705970737172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9445872513900345131196) (lf 819749693805658140)))) (node (node (node (node (lf 872488965) (lf 98960341893148) (lf 872488965) (lf 872488965)) (node (lf 3288719401) (lf 9371864823832450269238) (lf 3288719401) (lf 3288719401)) (node (lf 5973401673) (lf 7969732112650693017622) (lf 5973401673) (lf 5973401673)) (lf 3219847)) (node (node (lf 1171471) (lf 7896026211044618059816) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 1144030862041055310) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 1071971067906097200) (lf 16443580645) (lf 16443580645)) (lf 3162451)) (node (node (lf 1279055281468424212) (lf 94564442964012) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1035945575462789254) (lf 1130522264866586662) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104127393965) (lf 98960543219740)) (node (node (lf 57727112224777) (lf 95663954706478) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465229) (lf 936823494652854280) (lf 5436465229) (lf 5436465229)) (lf 13798732086116386390070) (lf 10939383872))) (node (node (node (lf 1006706695) (lf 112155286831132) (lf 1006706695) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 112155421147200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 3211535)) (node (node (lf 1171593) (lf 918826689403387944) (lf 1171593) (lf 1171593)) (node (lf 8389107765) (lf 1130517864806744072) (lf 8389107765) (lf 8389107765)) (node (lf 7986798663) (lf 1153040265150922822) (lf 7986798663) (lf 7986798663)) (lf 3440993)) (node (node (lf 88255274414891845003001860) (lf 7896161321232462676012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1130517868967493702) (lf 14027399367) (lf 14027399367)) (lf 1144045712696983726) (lf 92369916002344)) (node (node (lf 3154485291) (lf 7822239241346715402292) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 7969732107153134878732) (lf 16309215443) (lf 16309215443)) (lf 16577896681) (lf 963882476215304259))) (node (node (node (lf 11208417415) (lf 138546787237916) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1135024762163740736) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 8707800041680603316260) (lf 6376054863) (lf 6376054863)) (lf 3227943)) (node (node (lf 1946329107) (lf 6641611587432091074604) (lf 1946329107) (lf 1946329107)) (node (lf 1564855) (lf 1130494775464869902) (lf 1564855) (lf 1564855)) (node (lf 7047028777) (lf 1153051262549065832) (lf 7047028777) (lf 7047028777)) (lf 3457393)) (node (node (lf 88858040197222780681601030) (lf 810743596881182766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 1130538760896692312) (lf 5302231115) (lf 5302231115)) (lf 1657385143260479536) (lf 94564442988588)) (node (node (lf 130304812884133) (lf 7896125296833490157620) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 7674584203072756809742) (lf 14832803989) (lf 14832803989)) (lf 1040507) (lf 774711497837576220))) (node (node (node (lf 909820592747806859) (lf 6641611585233067819048) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362526773) (lf 1144024264971386952) (lf 4362526773) (lf 4362526773)) (node (lf 1990885) (lf 140748628820006) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 14429642899) (lf 810742497369554988) (lf 14429642899) (lf 14429642899)) (node (lf 116561924391044) (lf 1130494776001740822) (lf 116561924391044) (lf 116561924391044)) (lf 8389501035) (lf 3391869)) (node (node (lf 1384489) (lf 95663954591790) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 140754334695542) (lf 15906611405) (lf 15906611405)) (lf 16980549875) (lf 1135006073083625524)) (node (node (lf 91276186993368266130636814) (lf 900819985864589366) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804250415303) (lf 891794094777827348) (lf 135804250415303) (lf 135804250415303)) (lf 2089087) (lf 94563234840604))))) (node (node (node (node (node (lf 1106053) (lf 1144008871808172060) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 100062001102902) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 140747420860436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 115457101795695841518534718)) (node (node (lf 42333143932933) (lf 783718700582027304) (lf 42333143932933) (lf 42333143932933)) (node (lf 532533) (lf 1144026463994495052) (lf 532533) (lf 532533)) (node (lf 1990891) (lf 9076861025044543668262) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 1543675913) (lf 819749695416352812) (lf 1543675913) (lf 1543675913)) (node (lf 47834058006599) (lf 1130534358420930582) (lf 47834058006599) (lf 47834058006599)) (lf 7315693613) (lf 3539325)) (node (node (lf 3288670247) (lf 900815589428756526) (lf 3288670247) (lf 3288670247)) (node (lf 61028331806791) (lf 7674521149379438624776) (lf 61028331806791) (lf 61028331806791)) (lf 16980549813) (lf 100060793167926))) (node (node (node (lf 2483200005) (lf 98962489376796) (lf 2483200005) (lf 2483200005)) (node (lf 4362477609) (lf 9371900852629469298742) (lf 4362477609) (lf 4362477609)) (node (lf 14564384981) (lf 7969930271034297679894) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 9961593105863866925062) (lf 918826688061112360) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466539) (lf 1144052852273938510) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 140751984590896) (lf 15906676901) (lf 15906676901)) (lf 3424599)) (node (node (lf 122058542596238) (lf 900814489917128748) (lf 122058542596238) (lf 122058542596238)) (node (lf 44535120453641) (lf 1130538757541249062) (lf 44535120453641) (lf 44535120453641)) (lf 1135037413527748780) (lf 5235040284)) (node (node (lf 92919941079177) (lf 9298113871936450363438) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448841) (lf 8781587002582412951560) (lf 5436448841) (lf 5436448841)) (lf 17114783975) (lf 6442999872))) (node (node (node (lf 4764852231) (lf 138546787123228) (lf 4764852231) (lf 4764852231)) (node (lf 7852171285) (lf 1144026463994478656) (lf 7852171285) (lf 7852171285)) (node (lf 1728715) (lf 1044925280483147812) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 1712269) (lf 92365419823144) (lf 1712269) (lf 1712269)) (node (lf 16980091061) (lf 140754333794312) (lf 16980091061) (lf 16980091061)) (node (lf 15638257863) (lf 1153040265822011472) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 125906229469349) (lf 9371909854331165917228) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 1130537660177088582) (lf 114912455614601) (lf 114912455614601)) (lf 7449976937) (lf 963862690173468712)) (node (node (lf 15772016811) (lf 900818886352961588) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610133) (lf 7969930265536739541004) (lf 64327403610133) (lf 64327403610133)) (lf 17248985321) (lf 10939531342))) (node (node (node (lf 9740205152082650513412) (lf 1144031961552699420) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 918844280381472840) (lf 65424633159703) (lf 65424633159703)) (node (lf 2089183) (lf 8560262117887677497380) (lf 2089183) (lf 2089183)) (lf 3391789)) (node (node (lf 46732801187861) (lf 7822203208151649861676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047702576) (lf 1130538755930636302) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241449) (lf 1153056760375722092) (lf 15638241449) (lf 15638241449)) (lf 3277173)) (node (node (lf 100617059377319) (lf 7527091332868290822190) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 140754334580840) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219) (lf 95663954616366)) (node (node (lf 1062944631225090188) (lf 963869282075787316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 1153011674090078222) (lf 65426915254343) (lf 65426915254343)) (lf 2056435) (lf 92364211552284)))) (node (node (node (node (lf 1138823) (lf 918829986595848220) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 900819987475267638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 8781623037976501747732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099197104318)) (node (node (lf 11610988683) (lf 810740297138339880) (lf 11610988683) (lf 11610988683)) (node (lf 516139) (lf 9371909871923351961676) (lf 516139) (lf 516139)) (node (lf 7315726437) (lf 1044943972181000240) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 729111) (lf 9297978762848117375020) (lf 729111) (lf 729111)) (node (lf 98531217785703672605851654) (lf 137999715532836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68726792429645) (lf 3441023)) (node (node (lf 7046766631) (lf 7822338317239982850094) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 7969732104954111623176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664461525) (lf 1135007172595253302))) (node (node (node (lf 10000375941) (lf 918834384642424860) (lf 10000375941) (lf 10000375941)) (node (lf 7717969971) (lf 1144014369366736950) (lf 7717969971) (lf 7717969971)) (node (lf 778323) (lf 1153040261929697302) (lf 778323) (lf 778323)) (lf 3211529)) (node (node (lf 1171591) (lf 92365419708456) (lf 1171591) (lf 1171591)) (node (lf 1548349) (lf 1144030862041153620) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 1099009158747635760) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 1368227) (lf 9298077842039919706156) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 138003205521456) (lf 57730333810761) (lf 57730333810761)) (lf 7449731119) (lf 138549404860444)) (node (node (lf 92919873962120) (lf 1135002771931267118) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027423944) (lf 1153049057083326472) (lf 14027423944) (lf 14027423944)) (lf 16577781943) (lf 139646432993344))) (node (node (node (lf 9597689991) (lf 112155421147164) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 138546787237952) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 140748494602276) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 10134659219) (lf 9298113868637915480104) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 137998104920076) (lf 4362592311) (lf 4362592311)) (node (lf 16040911015) (lf 1153052360450097232) (lf 16040911015) (lf 16040911015)) (lf 3211625)) (node (node (lf 8412490009117514285188) (lf 6715425586424339398702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1130534362313244752) (lf 14564335817) (lf 14564335817)) (lf 7449944113) (lf 783720896249823267)) (node (node (lf 26941055082509) (lf 963869282075672628) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368595) (lf 1153049057351761932) (lf 14564368595) (lf 14564368595)) (lf 1153056760913527000) (lf 963886874261880899))) (node (node (node (lf 13490004101) (lf 6641602578033813061672) (lf 13490004101) (lf 13490004101)) (node (lf 135801968320663) (lf 1135017065582280776) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 9076843009546522525732) (lf 193520556818512) (lf 193520556818512)) (lf 3506479)) (node (node (lf 116558232961156) (lf 9371729710346070769708) (lf 116558232961156) (lf 116558232961156)) (node (lf 14295867593) (lf 1130512368053829652) (lf 14295867593) (lf 14295867593)) (lf 16040960235) (lf 3252619)) (node (node (lf 127005875314855) (lf 819750796135940142) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495254455082893324) (lf 1108015258960576620) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16577880275) (lf 98966985769012)) (node (node (lf 1433647) (lf 7896161325630509187124) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 9076861011850404134926) (lf 47834326425623) (lf 47834326425623)) (lf 1711436586065690684) (lf 1144006672784883740)))) (node (node (node (node (lf 1335443) (lf 1135002771930857500) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 7896125297933001785398) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401685) (lf 738672805482364950) (lf 5973401685) (lf 5973401685)) (lf 3162371)) (node (node (lf 13758472325) (lf 819747495453573160) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558540946620442) (lf 963886874261880910) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7315693605) (lf 972891874627551280) (lf 7315693605) (lf 7315693605)) (lf 3490125)) (node (node (lf 1261056275651919880) (lf 94563235004460) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 126458200129735) (lf 137999849750566) (lf 126458200129735) (lf 126458200129735)) (lf 130307900154029) (lf 92369915805724)) (node (node (lf 57727649128485) (lf 9371864819434403758126) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644899552838074382) (lf 8560036922513145774088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826975260759) (lf 109955995164736))) (node (node (node (lf 1220741) (lf 1135007169977434140) (lf 1220741) (lf 1220741)) (node (lf 12282388627) (lf 963880277192015936) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844098957338) (lf 7305658340891777351716) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3195149)) (node (node (lf 11745222791) (lf 7896107275837910876200) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 1144052852273938528) (lf 8389140541) (lf 8389140541)) (node (lf 7986864231) (lf 9002947965552190685254) (lf 7986864231) (lf 7986864231)) (lf 3318163)) (node (node (lf 29140078370853) (lf 94564443078700) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039095304) (lf 138005084799024) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 140203773485231) (lf 783718705078321192)) (node (node (lf 127554691580040) (lf 7379517383576880857140) (lf 127554691580040) (lf 127554691580040)) (node (lf 14430150867) (lf 738667307924226060) (lf 14430150867) (lf 14430150867)) (lf 140204310192311) (lf 109957605818435))) (node (node (node (lf 10134610055) (lf 116553870327836) (lf 10134610055) (lf 10134610055)) (node (lf 1098977826827436180) (lf 1135023662652096576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338135) (lf 1153030367264423972) (lf 6510338135) (lf 6510338135)) (lf 3260709)) (node (node (lf 14161207443) (lf 1134999473396383784) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 1130538755796418572) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 1153055659521900632) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 30239724216359) (lf 810743595673223214) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 1130531064315183192) (lf 14564270217) (lf 14564270217)) (lf 7315529777) (lf 94568939257900)) (node (node (lf 90673421238059478307651620) (lf 900818886755680308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564368533) (lf 6125057700878335901710) (lf 14564368533) (lf 14564368533)) (lf 140753999036632) (lf 138546787385411))) (node (node (node (lf 1006739467) (lf 7895981175048344272936) (lf 1006739467) (lf 1006739467)) (node (lf 1107986125593821334) (lf 9298122893429356281928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106994141370981130044981282) (lf 972868784883105830) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1237015) (lf 810742496161595436) (lf 1237015) (lf 1237015)) (node (lf 15369674957) (lf 1130537656821645332) (lf 15369674957) (lf 15369674957)) (lf 16040943787) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 95662746632238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832771277) (lf 1130538762373087342) (lf 14832771277) (lf 14832771277)) (lf 68727329415221) (lf 963869287243235380)) (node (node (lf 25841409253391) (lf 1135006070466150452) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 7305649324896429572116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345000124) (lf 94562295316508)))) (node (node (node (node (lf 1409359877) (lf 918833285130780700) (lf 1409359877) (lf 1409359877)) (node (lf 4362477615) (lf 963870381587415094) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332425) (lf 8560027923010472411158) (lf 53332287332425) (lf 53332287332425)) (lf 3293443)) (node (node (lf 43433863536651) (lf 819747497601056808) (lf 43433863536651) (lf 43433863536651)) (node (lf 2056381) (lf 1135024762163740750) (lf 2056381) (lf 2056381)) (node (lf 1908965) (lf 1098992666072973360) (lf 1908965) (lf 1908965)) (lf 3293523)) (node (node (lf 1279055281468424204) (lf 1135001672419377196) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 126458200121478) (lf 1130531060959739942) (lf 126458200121478) (lf 126458200121478)) (lf 1135037413930598604) (lf 100066497314844)) (node (node (lf 3288670217) (lf 1135002771931119662) (lf 3288670217) (lf 3288670217)) (node (lf 53331750412361) (lf 972852292208689160) (lf 53331750412361) (lf 53331750412361)) (lf 13798700558169410289718) (lf 5235040320))) (node (node (node (lf 2617319431) (lf 5235015708) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 954875276826345536) (lf 1482805) (lf 1482805)) (node (lf 2056413) (lf 1153012775078117412) (lf 2056413) (lf 2056413)) (lf 3244303)) (node (node (lf 14026924169) (lf 9298077839840896450600) (lf 14026924169) (lf 14026924169)) (node (lf 4094009373) (lf 1130522262853320712) (lf 4094009373) (lf 4094009373)) (node (lf 7986798631) (lf 1153049061244076102) (lf 7986798631) (lf 7986798631)) (lf 3473761)) (node (node (lf 99517413531813) (lf 954857685445673004) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 1130522267014070342) (lf 14564270279) (lf 14564270279)) (lf 131407344877742) (lf 900812295390167080)) (node (node (lf 11745468587) (lf 7896026217641687826484) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 8560027917512914272268) (lf 14430134419) (lf 14430134419)) (lf 16577896665) (lf 112156629106755))) (node (node (node (lf 13355901063) (lf 139646433083420) (lf 13355901063) (lf 13355901063)) (node (lf 3691307031) (lf 1144031961552699456) (lf 3691307031) (lf 3691307031)) (node (lf 8523604055) (lf 8781587017975575740452) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 1946329093) (lf 6715398563727063498796) (lf 1946329093) (lf 1946329093)) (node (lf 17114325175) (lf 137998239137806) (lf 17114325175) (lf 17114325175)) (node (lf 13282128667113555558440) (lf 1153052362060709992) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)) (node (node (lf 88859811120685952419553314) (lf 9297969756748374245422) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15772262603) (lf 140754334449752) (lf 15772262603) (lf 15772262603)) (lf 1657385143260282928) (lf 1144008874291871788)) (node (node (lf 130303739076749) (lf 918833286473154612) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 7969732108252646506510) (lf 16443416725) (lf 16443416725)) (lf 1007731) (lf 783718697226534940))) (node (node (node (lf 1155085) (lf 6715398561528040243240) (lf 1155085) (lf 1155085)) (node (lf 450613) (lf 954875276826361932) (lf 450613) (lf 450613)) (node (lf 1876131) (lf 1153030367398641702) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 12282159239) (lf 9297969755648862617644) (lf 12282159239) (lf 12282159239)) (node (lf 125358017413252) (lf 1130512368188047382) (lf 125358017413252) (lf 125358017413252)) (lf 7315742765) (lf 3416479)) (node (node (lf 26940786663461) (lf 1135002771931004974) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738445) (lf 666607514862911496) (lf 14832738445) (lf 14832738445)) (lf 16443662549) (lf 1144013272338382900)) (node (node (lf 91277957943850287122169894) (lf 918834384642506806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 936830091722620948) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529118) (lf 954857684640038940))))) (node (node (node (node (node (lf 1138821) (lf 810743593928343580) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 1135007169977516086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 7674737328758622568468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304358953199)) (node (node (lf 42334217805837) (lf 9297942731852075089960) (lf 42334217805837) (lf 42334217805837)) (node (lf 434217) (lf 9298113888429124780108) (lf 434217) (lf 434217)) (node (lf 1925283) (lf 1153052357631524902) (lf 1925283) (lf 1925283)) (lf 3227975)) (node (node (lf 188437) (lf 7822239236948668891180) (lf 188437) (lf 188437)) (node (lf 56630687948871) (lf 1130537656955863062) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 3359103)) (node (node (lf 26940786663433) (lf 9298059828740921819182) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523106831) (lf 1153003977105915912) (lf 44535523106831) (lf 44535523106831)) (lf 16443547861) (lf 954863182198366262))) (node (node (node (lf 10000343173) (lf 1135006070465789980) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 9298122883533751631926) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 8781587010278994346006) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 1216014783430647814) (lf 92364211748904) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2056371) (lf 9298122900026426048596) (lf 2056371) (lf 2056371)) (node (lf 2007269) (lf 140753058463792) (lf 2007269) (lf 2007269)) (lf 3473751)) (node (node (lf 303139) (lf 918828887218683948) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 140754334040102) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 117658683621404)) (node (node (lf 128104447402149) (lf 9371900848231422787630) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223437) (lf 1153035862943596552) (lf 6510223437) (lf 6510223437)) (lf 17114783959) (lf 138549404860480))) (node (node (node (lf 2617434119) (lf 139646432968732) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 116553870327872) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 1071946878650023972) (lf 2056403) (lf 2056403)) (lf 3440925)) (node (node (lf 1712265) (lf 1134999473396236328) (lf 1712265) (lf 1712265)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 15638257831) (lf 1153049061915164752) (lf 15638257831) (lf 15638257831)) (lf 3260771)) (node (node (lf 99517413499013) (lf 1135001672419639340) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 140754334302278) (lf 128107668906183) (lf 128107668906183)) (lf 7449976913) (lf 92369916264488)) (node (node (lf 15771984011) (lf 918833285130879028) (lf 15771984011) (lf 15771984011)) (node (lf 1531272257522515988) (lf 8707800028486463782924) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17248985305) (lf 6443089987))) (node (node (node (lf 11342520455) (lf 138546787385372) (lf 11342520455) (lf 11342520455)) (node (lf 100617327796375) (lf 954873077803106376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315920) (lf 1153040262869221412) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457325)) (node (node (lf 117110136283283) (lf 7895990184446622285868) (lf 117110136283283) (lf 117110136283283)) (node (lf 581699) (lf 140754333843470) (lf 581699) (lf 581699)) (node (lf 15638012073) (lf 1153056760509939822) (lf 15638012073) (lf 15638012073)) (lf 3342709)) (node (node (lf 96218610196615) (lf 819750794927980590) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495254455284244554) (lf 1130534364192292972) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 7986896979) (lf 1135002771930857507)) (node (node (lf 1062952877763674252) (lf 98962489589812) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 1153030365788028942) (lf 48934106488855) (lf 48934106488855)) (lf 2056427) (lf 963862685005709340)))) (node (node (node (node (lf 1204359) (lf 95662746484764) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 9371846809433940754486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1153040261795479572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 13758472331) (lf 810740298346299432) (lf 13758472331) (lf 13758472331)) (node (lf 516123) (lf 1135019264605683788) (lf 516123) (lf 516123)) (node (lf 7852597349) (lf 1098987168514752560) (lf 7852597349) (lf 7852597349)) (lf 3457353)) (node (node (lf 172041) (lf 9371765739143089799212) (lf 172041) (lf 172041)) (node (lf 98531217821732469624815622) (lf 1130517866685792292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68726792233005) (lf 3473791)) (node (node (lf 57727112241161) (lf 7896125293534955274286) (lf 57727112241161) (lf 57727112241161)) (node (lf 100948774286038799349235726) (lf 1153011673687425032) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664330421) (lf 1135007169977540662))) (node (node (node (lf 11074117765) (lf 100060793061404) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 9372080996614564446262) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 9076861016248450646038) (lf 778315) (lf 778315)) (lf 3293449)) (node (node (lf 11745222791) (lf 1134999473396121640) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 9372081013107238862932) (lf 4362575925) (lf 4362575925)) (node (lf 7986815079) (lf 140753461166128) (lf 7986815079) (lf 7986815079)) (lf 3473755)) (node (node (lf 1400995) (lf 9371864818334892130348) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 138004279394352) (lf 48933703852041) (lf 48933703852041)) (lf 69826438324303) (lf 139648916504604)) (node (node (lf 127554691580068) (lf 1144009971320225838) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839167571) (lf 9076861008551869251592) (lf 5839167571) (lf 5839167571)) (lf 16577650871) (lf 109962102161480))) (node (node (node (lf 10134560903) (lf 112156629106716) (lf 10134560903) (lf 10134560903)) (node (lf 846776247694688404) (lf 139646433083456) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353237) (lf 7674737337554715590692) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 12013707411) (lf 963862685677174824) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 1130531059214909452) (lf 4362592303) (lf 4362592303)) (node (lf 16577781959) (lf 1153055658985029712) (lf 16577781959) (lf 16577781959)) (lf 3309929)) (node (node (lf 8412526037914533249156) (lf 810743594733699118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1130537660848177232) (lf 15638077641) (lf 15638077641)) (lf 7449747505) (lf 783720904101576748)) (node (node (lf 59926672416805) (lf 98962489475124) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416787) (lf 9076861010750892507148) (lf 16443416787) (lf 16443416787)) (lf 140753999134952) (lf 116554675683395))) (node (node (node (lf 13490266249) (lf 774711499179786280) (lf 13490266249) (lf 13490266249)) (node (lf 855784546461073558) (lf 1144024264971239496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193520556769360) (lf 1153049058962374692) (lf 193520556769360) (lf 193520556769360)) (lf 3359035)) (node (node (lf 116560313360530) (lf 6715425585324827770924) (lf 116560313360530) (lf 116560313360530)) (node (lf 15369609417) (lf 1130517865612050452) (lf 15369609417) (lf 15369609417)) (lf 15906726091) (lf 3277175)) (node (node (lf 127004935774343) (lf 9297978763947629002798) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027432139) (lf 1130538762238869612) (lf 14027432139) (lf 14027432139)) (lf 16577880243) (lf 98966985883700)) (node (node (lf 26941189316623) (lf 963869282746941492) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 7674521155976508391444) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719085) (lf 783720896249823260)))) (node (node (node (node (lf 729663413244969092) (lf 1144009971319816220) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3288719405) (lf 918834385984782390) (lf 3288719405) (lf 3288719405)) (node (lf 53332287348809) (lf 7305649325995941199894) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 13758734477) (lf 7379517376979811090472) (lf 13758734477) (lf 13758734477)) (node (lf 1564861) (lf 116554675683406) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 1044949469739221040) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 237595) (lf 954857684640202796) (lf 237595) (lf 237595)) (node (lf 117661167575174) (lf 1130512369261789222) (lf 117661167575174) (lf 117661167575174)) (lf 139104127590605) (lf 95668450738204)) (node (node (lf 2751766537) (lf 954858784151945262) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 1153012773199069192) (lf 1712209) (lf 1712209)) (lf 69826975162455) (lf 112161125400640))) (node (node (node (lf 1351813) (lf 1144014369366392860) (lf 1351813) (lf 1351813)) (node (lf 16308953267) (lf 109957605818432) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 7674593222366639472676) (lf 1827037) (lf 1827037)) (lf 3244301)) (node (node (lf 1171597) (lf 900812290893873192) (lf 1171597) (lf 1171597)) (node (lf 4094074925) (lf 137997836484616) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 9076734941847163109446) (lf 7449927751) (lf 7449927751)) (lf 3375457)) (node (node (lf 88255274414894044227608610) (lf 1135001672419491884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877768) (lf 138005219033136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203773452463) (lf 810740302842593320)) (node (node (lf 127554691563656) (lf 7527091336166825705524) (lf 127554691563656) (lf 127554691563656)) (node (lf 16309199059) (lf 7305649320498383061004) (lf 16309199059) (lf 16309199059)) (lf 9372058511608756486326) (lf 1135017068199903304))) (node (node (node (lf 11208351879) (lf 117653516173340) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 1144030862041055296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338127) (lf 7969930278730879074340) (lf 6510338127) (lf 6510338127)) (lf 3162407)) (node (node (lf 945853788350218387) (lf 1144006672785342504) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8523341871) (lf 140754333827084) (lf 8523341871) (lf 8523341871)) (node (lf 7047274569) (lf 1153056759033544792) (lf 7047274569) (lf 7047274569)) (lf 3375473)) (node (node (lf 30239724199943) (lf 7822230230848925761582) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012041) (lf 1130533263338471512) (lf 15638012041) (lf 15638012041)) (lf 7047094321) (lf 900814494413422636)) (node (node (lf 90673421238059478307651596) (lf 900818887963639860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771093) (lf 738668407435853838) (lf 134704738771093) (lf 134704738771093)) (lf 140753864818904) (lf 139646433230915))) (node (node (node (lf 9597722763) (lf 774711501327269928) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220062870) (lf 9371909869724328706120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892581) (lf 1044926379994775590) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 5838921751) (lf 7822230229749414133804) (lf 5838921751) (lf 5838921751)) (node (lf 14295867525) (lf 1130538756333289492) (lf 14295867525) (lf 14295867525)) (lf 9224444023324234301610) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 954858784151830574) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906513101) (lf 140754334629998) (lf 15906513101) (lf 15906513101)) (lf 68727329169461) (lf 98966986031156)) (node (node (lf 34637770711055) (lf 1144013269855109172) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215052822) (lf 7674584206371291693076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513899808129212) (lf 900814488306286620)))) (node (node (node (node (lf 2483101701) (lf 98961281417244) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 100062001217590) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 1153011674626949142) (lf 6510288981) (lf 6510288981)) (lf 3416479)) (node (node (lf 43433863536647) (lf 9297978760649094119464) (lf 43433863536647) (lf 43433863536647)) (node (lf 1564851) (lf 1144031961552699470) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 1107999865461932080) (lf 15638241445) (lf 15638241445)) (lf 3391829)) (node (node (lf 1237135) (lf 1144008871808335916) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 1130533259983028262) (lf 1646665) (lf 1646665)) (lf 1135037413930598572) (lf 100060054863900)) (node (node (lf 7046832169) (lf 1144009971320078382) (lf 7046832169) (lf 7046832169)) (node (lf 5436465225) (lf 1044909887320358920) (lf 5436465225) (lf 5436465225)) (lf 17114783987) (lf 116553870237760))) (node (node (node (lf 4764803079) (lf 116553870213148) (lf 4764803079) (lf 4764803079)) (node (lf 7852171315) (lf 963882476215304256) (lf 7852171315) (lf 7852171315)) (node (lf 1827027) (lf 891802890870849572) (lf 1827027) (lf 1827027)) (lf 3424531)) (node (node (lf 1712271) (lf 9371864816135868874792) (lf 1712271) (lf 1712271)) (node (lf 8389107757) (lf 1130531058946473992) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 9076861042636729712710) (lf 6912794663) (lf 6912794663)) (lf 3490145)) (node (node (lf 95119098552453) (lf 9371900847131911159852) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012103) (lf 1130531063107223622) (lf 15638012103) (lf 15638012103)) (lf 139654017663150) (lf 918826693899681832)) (node (node (lf 11611234443) (lf 819754094670823476) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 1153011673955860492) (lf 16309182611) (lf 16309182611)) (lf 17249001705) (lf 1144026463994478659))) (node (node (node (lf 13356032135) (lf 1135023662652096540) (lf 13356032135) (lf 13356032135)) (node (lf 7986405415) (lf 138546787385408) (lf 7986405415) (lf 7986405415)) (node (lf 8523604047) (lf 9002947946860493013028) (lf 8523604047) (lf 8523604047)) (lf 3309863)) (node (node (lf 3557007381) (lf 783720897457799212) (lf 3557007381) (lf 3557007381)) (node (lf 1564847) (lf 1130512367651176462) (lf 1564847) (lf 1564847)) (node (lf 15638257865) (lf 9076870070726705397868) (lf 15638257865) (lf 15638257865)) (lf 3178869)) (node (node (lf 88859811084653856798556166) (lf 9371756733043346669614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1130533264412213352) (lf 13758980235) (lf 13758980235)) (lf 1657385142991847472) (lf 1144008871808360492)) (node (node (lf 130304812884109) (lf 9298077846437966217268) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406036) (lf 8560027918612425900046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1007723) (lf 810740295393411100))) (node (node (node (lf 24740957888523) (lf 783718698434543656) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362526761) (lf 963882476215320652) (lf 4362526761) (lf 4362526761)) (node (lf 1925351) (lf 1153035864956862502) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 14429642887) (lf 9371756731943835041836) (lf 14429642887) (lf 14429642887)) (node (lf 125358554284164) (lf 1130517865746268182) (lf 125358554284164) (lf 125358554284164)) (lf 68726792478797) (lf 3441021)) (node (node (lf 2751782949) (lf 1144009971319963694) (lf 2751782949) (lf 2751782949)) (node (lf 15906480269) (lf 7674512142180183867400) (lf 15906480269) (lf 15906480269)) (lf 16443662517) (lf 100066497396790)) (node (node (lf 91277957943850287122169870) (lf 100060793143350) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 972858889278455828) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902529086) (lf 963864884028997660))))))
set_option maxRecDepth 524288 in
private def p23115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37260868c188de3313c6e98c410032315c62c831f06522e2c7008c37009612fc0c28dc918c20f9412f8d8b0cc219d4378859d0ac237a26e4cdc918b1380601581a900e1374e6e98c589beb00ac0384de78dea18e26eec0750141375601380708c5f127431746e78cc215e433a86e69ba3012c6fa466f821e2fda317c3d51ba10d1e384866f05290c561ea8bf6803331646ee801900b22f6c0298b8b00ba306402f8c370072379c6208347098a061c6ea862f0d6a197c21f84bd062a318200ccddd003231626e7c3d51aed10fe09481871b9d006600c804f1832381c028804f06b2019c61b8c1904ba380200ccb8b189e10fc6e1805b186e062c00c4e0f896e0e2c1864485890a14f2706c25d1bad37766ec8b8b18b23774705c4c506960c626eecdd91716377462c4d5b825a356a6eec357189e374c62b8e0d186e382c6e98c5702f637746fcc04b1bf1383662b81a91c1701c40138e0982222fda703c10d18ad37d66eb8d8b04b637d46304e05814a18f4343447988f214f2701c44508821012700cc37017631045ed818503de225c4408d9505b20a941034dff8536081a6fec25d02c137ee1bf83009bef00c46fb4df99b9637046c5c1291b15099617382651b5e375c6e0cdc10d1537de1bf82fc86fb0df41b9c373089537d61ff81029be7167c2444df1807e372a6f7c33f09d105de09681769bdb1b7c6f5c6f50dd137a662f85c518c5379e0858c569bcb04a401e8d8b897a362a6f1c4ed0a79006601f80190b860194630862f04be1ad432f8dd69bc3130429e4ddf87c2096c0814ddd9b9231826edc1c50555376662c8dd3087d374601a8dd09baf04a425f81609ba7172c6314019803200746e94dd580ca041400c8dd397ee0f5424e8dd186a60bfa6e7c1ef02bd37363458dc102bd00b60168d6c9b970b9c25d83e5061d37262df8c629b8f15842ce4dc5800a129c1e982fe9b87042460c4dc18d6a197a6dfc48d09b936f626485b7090a150a6ddcd730d9535d60f8815e887f044c62b440d868235d2205c40b087e10326dcc05f1a7936de1da84089b6b15a425384889b67129c1e98d769b4709946d14db1803e006c5dc4daf89760fbc1874dad8d6a18ba6d5c04f00e109de2678053063509d613a829f04ed009609380249b4704a46d14da983da14fa6d3c12903de057c6d2c0a10ddb196c31ec6ed0c79368e259804702c109660a180e904ab096414c8254862b0fec18a4da1887a10dc16e860a8a4b033407545238a4a11e429146678dba199a6cfc4b109b936760dd81fe9b3712ac0a84d9984da06ba6cbc3d10895365616c826e99f707fc2ed8cfa9b2719d43684139824e008c0e9813880ef033403b80169b2304b40bcc4d102f119ce38982950d0219ca1dbc3b70ae11a163428d8f8dee1b826c6c12f037e005a6bec03f1af9362e12f81609b1312fc186c2e70619361e173804b061d1b9636a86e49b0b04b426684889b0715043154d81879a35da6bfc5410d9535f6173830d1af7019434186f50c5535e6198832315711a8637986a099ef176467b4d7786aa35d601582fe8df712242f2856d0895187e37d861f0d7211aa6b9c6f50d0535c609381388ad717942b546538c6e194a2b5c56b089500961208491004a04ea6b7c58f0be935b606680ec86d30d6c1b4460d88ca0b8c3064d699ad211aa6a8c2cf1aa1143e15f850f0bd935ae2368d6985ca359e35f86c10cf9186e2f0844f0b0617e21e2c50719ed046e08b846b078a046a2fbc4510bed03ce2f085f50bee15a4250848881df03bc00480f285f700d417d46198006186c30c4d658bc6167c305843f0ae1358e23686031ac333cc35b46418de619026afc2e10c1d357624f81a709d10f662488138879f0f3c1ec844a9ab7131c0bb4d59846e0aaa6abc58b0ba5355611782709aa700d40784d51856a0b926a7c0cd0205183e2f1860e9a9b04ac01b80169a970ed42254d49867e350a6a3cae308953516255803705f9194637b865086870ff41a183169a87131418c40cf819e0aaa67ec4a50a4117a62ec85e88d3333f434c4d4189da14e269fc5e302f21334268860e9a7b134c18c4d3b89a205da69cc12d02f11a5e34b87090d6d34de0de820c8c53115c1c786290d2d34d6695846c9a67134c18e46378dda18da698c7090d2d34be2f085f68d471c243514d2d8c8a1ae2311c6230d31199637e86648c5318a435b846c9a5733d435c46218c421a92694c1bd1a1118262f186089a4f13b428f47078e0e1572692c4c90a71348e0de82089a43120424285389a3f11dc23c85389a3b18943814d1b80fa13e468747078e0e1c2436b4d199a0a14243808d178aba1b6e31186da9a0b0af46824d1599e61be2689c5db08be14a42fe4d11825e04c41554d0f837a079a677c5db0a5233ba686c5e1058e146c2fc45eb8bb217aa685c6790c8b1bf43224d09827a0b0c0f043f5875e0fd2683c0d90ae60f7a682c5090bd9340e1178d01837a0b0c1554cff822e046a362ccf50cf119fe25382fe8a831bd432b453f8a7e11fc2a046278c4e19fa30bc6170d8a11d267dccfb0c0533f636e870e99f71c3c335c6dd0cd519a6384866899f30ed41ef4cf78aba17b436c8cf58dfa1bea679c7090e0d33c616181e299df0b4422f860319db0b94325c7070e1219da312c6250c9533ae1d0845708d933a608b82b30235) (q (ReplayFast.packedGroup 6 0x31b45de8045097601d418686870c7a028a62fc4b10aae31345eb85c7008a31241868dbb1b25317625182fc989713942e185c90ae212225f9cbf317ae30cc5da8c4b004204a403a8d8b05fa19641b086350c32036c0444c5b835e1b843774c5998ae12fc0f786608e130294376815e8ddf1bbc628832318c91986346866102bd1bf637e8c45030a30ea37ec18d033e30ca37bc4cd02e91bd661f855718a51bce5fc832317e91bbe196832118a51b86269831a8dbb131418d46d58086369a1e2c5d907891b4e2ec8d188d9312cc69d46c7896e36c2360c3531be91afe0968d3e8d6b016c37046b38076370a21fc03d087d099602582648d630b9c6d743d980963832093c12707b1143e2ec850e8d5f17846b7436987320da209bc127026d04ee093813a823b045c08e4119822e04620b1c12902c5056e094815a861f0b9c187415f8252057a0aec12902b917fe2ed85fe8c0b176c30246018bb618022fec5db0bf91a062ec8d0486170b9c185431185ce0c422f6c5d90bd9180e2ed86028c9b1a0432646718d8219c234ac6c10d7d19d636086948c6319d431846158d6a185230ec6b50c391a2e35a868a89d71b7427546938dba1a4a347c6dd0d1d032e37980ca8c7f1bf431f46918dfa1a4234dc7090d351aae36a86ee8c6b1bdc31a43b38dea0eca001c6f5000513ae36984ea88eb1b2423a46a98d8e11d221ac6b308691a7635784348d371aa421a46718d6210d231fc6ab08690ece34d83b28c2b1a741d942958ce20a52065c63f0195000e30a80028c3b18740014c57897e012c1c3830c989f01147074c418096375a61bc3291be130660958d9a876f17941db4139892a04e25fbc04b1b1117de2f085f6804b0664012434380ba0d0a5edc4c71ab915c62f28570839304bc0e4460b8bc6182a0bac12d02e905460958150829f04ac0a7414d8256053227bc5e709ed17d62f085f48be717842f945f18bc217c211dc131047517e62f085f897730b042f54b8b80b62e2a374c4cf18b118362f1860c8d5b11446864319808a012c5ea41eb86f20bf2078c2a5054209c200cc019189e03c402286e8803300641a086ac80331ab40f5804f0632132c00c8c5c8dd337ec5ed40198dd2006231cc5830c2507ae3568c19177201440f580bb17b6010469e80f083d730640868c570d5a0d2431c8049189d07960f2829b03d52ee660c8c37008e18e46e48c568c731ab407880190c723174374c54d188118e61a48053062b132c18c427786920fec13b416189da1472078c31518ae38243568639003231040c48bb91832013c62784b1062a315c193854d18ba009c06681610dea1b2c26e8dbf1b26318c2458c5b18be17bc27683dd0a3e03c46ba86e897730c547034b0f894637da341c2d91a050c56620863902a6006435684d5035e1a0c18f802b1bfa35fc62d8c190946041c18a82fe8d0718e462786ad1ba22fdc0838d7f183118e600c8c4f0d5a2c3c61b80510c720c7c1938c57005636cc620868317ee041c60c8c630b8215342a98c5d18b613b42518d811b0a0bfc2b8842504ce034c08146838d5a00ac00c83d505fe128c2a98c5a8c7330dc31c8bf70d06315c0868d5318311ba61618d8d03c11a0e6208dd90d051b860668e108d0731846318c4f05ce2fdc6e78019033e367c36586f50d0636bc60c84b1061e0f843568051019a040c12d86e9004e171c62f85610b361b846ea84291ad91b8600c8c4f09620b9c5fb8dcf033e367c36586f50d060c3c1f086ad00a23064066810302ca17ec62786ad01762f6c707853f18b918e661b86ad00a2313c00c81070222306462b8dcd0dc205e45c581ed02f6367c08f86cb17b61bd406086391bba2ee26e6c6ad0032123c6d98c5e8dc331046308019033e318c0888c570032313c25882e70d5a171c62f848f048a364c2b086cd0d961bdc37a86e10d0615e418783c307c20d5421546618cea198232bc18d1b99058609482e70cae1a0c0b08ddf061d384e1f081029aa7315c62780cd1c261a2c35a86cf1882006419384b1033e367c6c98dbf0a9a122c62f8c5b18ba0f742768d530afe3612709c6ad00a2006419384b105ce0c3c6e583e118c2384613681029bfb154c00c4dd19b9e1ab400c84b1031a137436586f50cae373460c804f019a37426e7c6ad0916373a6fdc0bb0d5935fe01583551b55357e2308d5e9a7706346c58d7f09b92e2e096826d1a751a7e37e869e8ad70b9c5c543c18ad6112c06a83c09b2f0f6c6cb46ad8d5a31026f4c12902c1373609484b31bf935d60188d749b6304a470781f91b9905e602d812d04da05e26bac0190962367c6df848b1bf6316a5c5c3e7061d1ab65c581130d591b460948d748d5b1b4462b8b8b1b621b445c581091832017418e80190996153462e46a5886a1a9437986ac9b8712cc21f4db187fa370a368cb8b021e315c5c58c4f0212306401f8019065606845fb83d5005a36c403286310cea1b446c98c5f0b8e318a6ecc5c118c5364e2478d9e9ac7364c3184c5980ba100c18d466f889a0f7a00cc66f18b2131400c831f1ac6374e02983189ac737645c546f188b2358a337c66f17161bc46e98c568de31bc43378b8b00a230dc0278c1904ba313c25f803918b2170c2e48c6118be0fbc2b0859d0dde1b5432e8e0d030a3102337cc4f003231641948c570c5e19ba6e9c6f1009e) (ReplayFast.packedGroup 6 0x30a343c8b3095631c2061cc131a1e334465f80a519b20c9c5e888b318e200a4654863d190a030c5ea463d80a201c2061c18903de2202052cc1317a232fc4598c71005233446548b6f0356127c0a782c31836321425f804b177e0c8466480bd01862fb45e78d0f09d207bc03a84c119be0e2c052899b0c7a105c3438310977f2f545fc88b318e206ac24f8bd1197e03045df4c1b835600a40288be0977f0e1c6548bcf00ea2efc66f8c17898213a260ac58b076d304e4598c71005232a40638cc90aae33640d58be5893e05325eac0bb17d92f46654835706a22f8c66c48b381762fe46548c13185e06445f6804f182a22cc1c3838917aa32fa459cc15009e33446548bd119b2350c65f8321014e2f944594c1599520d5c2ab8cd8982704346684bf9818e33225f9c54d17a92fc61bc8cc897a72f4c66c4be5835232125f1c55719912f86263849f02ee05d40a7868302992f7e255814e97bb0a840f34bd9895605325ebc0531c152f5618a8cde913709d412e889a97a733245e8c55719512ef6259818f02bd198625f804b03e20e143304205840a133469c46f7840a1bda5dac2db04e51bd61df856f01ad15ae11e80ee87cf01242b540a38af61222020c04106ae028c68680188147028c1ab8040861711ac31f86b8814701041aa86f5008a00641c380a300a2010418f8bb518ca311403780c1177a01d45df8c69099a05d40bb81ed014a18f4343830b1b960f9c636826d18392efe0228c4f03e638125dac6f50082011400c83870146014418f84b1061a1a1c31e8bbf099a01bc060817503da029403a855717692efe00c85570a96311a534c237076d1bd600c8a690de92eee0e28488976f0f741804a698146014469946f3830a0f62051c0a3003201045eb86f317ba0d6468246f381462f5400c80410de62f645eb831f0aae2f7c5f285bf17c6225e0c28df88de72f5c1a58d04814701041ab80190146225c61940a380820c7c37980a30031225e2ab8c3a8de70064020834106ae1bd2370cde701411b5616e82aa8d1334842db431d89960c7232bc0470cad0c6634d8642814f010c62c404180320c6436a805100822f4c0538071004e1bca053c1a91a19010636a80511c021b540288df500320c6405386d5182a010402886e102f61bd41c38897176e01042ab8a6918de12ec35883ef04c2171c3448c6b0d56371a5dbc10d0aae319244bc10d112d29ae07380d694d3155c63685c118dd225e6228c4309620c346b986cb1b663124376c48f09b91b5605383190daa225c5eb8a6917aa2f4c0c286ed021a09d42e18bdc94d334645ec8bd5097e2f4c023817b07b2197c345830f07ce315a44bc6d50632225c609810d177e30e244bc019014e225c051c3870182028a44bc3190daa346460b8c550b96314236ac0190daa3432384c3d505fd1b5605380191a7606bc0608709070e314c61a8c3f176e2fe425980750da91c2637e88b28ddb22d407b88968d6b07bc0af40a786321ad45e98019014e1bb431786f3820e2f42376cbbb17be014c5f9854b17c11ad635a80511c021ad402886e1014e0c6400c8c5f08560f5437946b5814e1bb418c85cb183e1ad4317810717e11ad60538d3b0dda29ac00c83870b9631340c286b48ddf00ac24e82fc8d6b172c62a84bf0d6a3132376cd3b0632006438486fd18be306c02080c10dde29a403a839f0dd9306e25984bf18a51c2661a832318751bce08386f28ddf2ef41918bb68ddb07bc38440a780321bbc05386ed17ba34641908bd88ddf00ac02886e100e206a437740a780320c6462d8d53014e306c6288321070e30e425f86b498a304346284c5b8056014c36e8c5b00e1305660e85571829354e6218321187d34fe1118cee9a7b0f7433f4d3b80a60c5a68cc0530db9029e05383211886061461c4c6388ca049260dcc1b0642305a630c35f00f5317e60e8323182d0c66015831898af2f742e58be4814f30d40c28c3e8147011462b86870c7a028c053807503de2ed25fccc53186a062461f4bf5808607bc259815e97e7132c18d4bbb97be0c8c5ec4a69987e0c8c62246ed97ba0cb45ef46b5808607bc0af86ed014d0c6600c86b5063229a232dcbf71b82310218cc5cb009e0c5c5358319070e2f9218cc04f062e36ac0bd81a9018229ac18c82e71776013c18b81a914d60c642e58be5018206a40bd865a977718bc5dd465b8cb62efe2e58c3c8cb712fc0f7815f0cb618f405280750b962efa5ddc49d0b862fca535c5cb18a929a600c86b5009e0c5c03880c102f606a45dd8bf514d20e1c5ee8bd51bf22f8c2df8be494d329a4630841914d52fd618b8bf4977700645fa832106322f746218bbb18720e1c0f78075097e1c225facbd9186a30fc5db804303de01d45fa80cd0206096c05086ed02b51ad60278071009e1ad418b8bf90dea317c6cc8c63070e17045f24c5f809e0c5c5fc86b50dea03040bd8c5f070e34365eb8d058aae2f7a35acbf9009e0c5c0d78d051a1a1ad46b68d570a4934365fa838717ba04445e845698bae15a42ea4d0594d229ac20c8c650aae310a631ca0b050228c25facc5102222fd25fcc04f062e318c1cf8bf89a070a044df4c638dde0f542154bf9809e0c5c3778c6306462fe46d9825518d609141d489e698c7013c18b86f498c30c645ee8c43187212fc0f786618cc22fda62fcc5f17be))) (q (ReplayFast.packedGroup 6 0x384704c2c119fd36560b28d948c5b11743164e0788b211aa702c45508d510c61d08e0484c733cc30185ff0862098c1a34e05883211ba300c46b1ac21802700c41307e90a5616c82949bfb1194171860a9bf716142f94675858619d41284df7858604f433a8b6a9be7146c2fb45a58b4a37ca631c2e318c50dc61b8837b089537c62508d98976f00d45db4def80a206a43604de1809e353a6e0c3e71b820d126efc5830be937761bb851c9bb3025c28e46c780961b1a6ebc0c10359364e19d8d929ba70cec6e94d359a6a17b26e9c3771a89374601784a503ba05326e7c4c90a79373616085ec9b9303844cb44b7864a12da6e3cd451b870ddc0f34d3b881234ea6bac4a300560d446ba4dbb868201626d8c4ed1bc136be30885f49b5702ec1034d7d830e12fc6be4d8380ca360c36846538ca6022a6bdc03f1af630da6d3c0350a49366e01f830e9b3313b46c24d93894635d26c4c47f0a4136060a381e09aff128c1a68d7586ee0bf26b7c25f0ed1358e18f84e89abb01d40454d53807a1b426a4c425080934f6302826303f91abe22782c50d5d34e6043811c9a670e64043811d090a0daa68cc4630b5e04042044d0d825e04b41034d0581f603fc00b4ce588b2176c08b863e99c7115422c8a5c8d4f188c3534cdf9a5a11b2338c5d90ce12ebe14d829702ce2eba66cc4a902a1083e2d384610c15082e10782a1041533460b282748ce319c42f64cc985b20594078820898d314241118c68997f0e6c634464b8c961802654c13303a91bfe0aa81fc87930f2437f4c858442329a383c0d90e0d31c62d4860a98db06ec10b81d686d70d6c1b54c6b8b0a17d2634c2d10a52117c37b43c98d420f22632c1711b29317e30e847498bb0b443004b6f88be2dba62cc2bb0aee17aa62bc303080931260498c4898a704f41274c518a56180a624c08d002d30be09e81ac983708bc1294c1788820e02608c4a305fd19c6338870282d705ac1374bf98d8a17b25f9c5290ded2fc61ef8bed888a0e025f1c5ed06970d2c1b34bd386b60d9a079c4c901e52f3e6798602977b060463b4baf815e081a5b7c5290c052db616084f90bd92dae09e82508e131b6c2af47078ae6094a1c8c35b07211bde38386028d13132434446998d320e32359c5330c051a1e06f8cfe8ceb0a940f14635885e0daa316c5990c0115ae058820c89bb347c60b44858d26192221fc4cf1ba50d2e33a8702862f1c04349836a85f700d462e429582ca081a114c05d062d081624f81f7805205320fac1910d0d057e1a58d18824f12746f740cb897e057a053c0570409016602c831480bf2f4c08f805e814b12ac1a681ea8113015c37b405f8e12017c64280a5175e2fb401d8b6b16da02245e780cb18ae334431783d519b2029c638801f024e019418f833117e20bea093c491003e12cc01d862d0c5619442a0812702761acc5de8de904520adc0fa81f7068e198c0eb40a780be321438480350196315c66883d501122f3c5f684ab06020cf417f8379197e0c7c66480a71951032e02f8c85014a062c5d740898e1200d402f8c8517da02945d7808919b2063c25982951a7a338c24780cb19a20ccc62c8d6309b9032e0448cd90e1200d414a8d3d19c6123c02f8c85096602945d7818f17da0f5417f84ab18e210fc32c80ca887f02945d7801b0ca215ac09d4295863e0a521f1c48109090a5602f8c85014a2ebc5f6808919b212cc0c78c590c561504065c43f195102265f680a5175e006c384803500be32143178cd117c632fc25f832901120d3c66483871afa06045b78c7081131c243178cd1014a2ebc5f18cbf0652017c64284bf05ce127462484c117da01d400d803501b204a401d8b6b16da0bf41b084e902f63164316862b0c6a18642a08d73011602240af8c4107ce0c3c15e81f503ee08ac1f180cb05292f8e384833f0c5e33440528baf1a8601740858c2e8e1302945fc8bae891712ac628405f80be306c66c424d806612a4126814e80bf122c65f8ca900be2fcc2ab833b19910cf619e8708891702945d78ca903422fb419584b118ae3344245801f003631c45e78c1106f22f8a245c4b1014a2ebc1958ca903422fb46be838719920d3462f848b0922123c6388c5319c5317e0528baf06562fb401d8ca9034201946d686cf1b3d30460528baf1a8a0c041a683d5199230441c3801d1af90c0625580370601316e27a81c897a72f4c6174c59803600ec0324c49983633646248cde98af02940898bae98a70f4c628c03705fd31262a68ca8987f0cec0f54c3b869a34f261ac49d069e07aa60fc0351a7907ae01881ea97c3069c5f046d189721b4260ec05f1a912f461218bd0983702945d78113021e33443178c1097a3125c09d44b7896e006c5e844f786ba13da609c22f04e52fe60878c1097ab360c0af4bd1870a35f25b7c17b014a2ebc5b78bd3185e2f4402d8be097a702940848bae97a332140c38ca8916718cc0454687804607346b84345808e09746f440a59952029466c80c717c5029605285cb19c9030e11782d904e5029605280c3068a1a1c5e940c3814a014c06188b318e22efe014807091030b0c687468797ae0292061cca9014a014c03788b318e206ac5f98cd8814b22cc6388cd1197e029466c83270182030c0bd81a5190a2f5465480a717f1030e60988b318e200a4343814f0586) (q (ReplayFast.packedGroup 6 0x34e6043850b1a71084e1098efe847708ec0924eff837607f277cc2c10c8a33d461d85ed00fa3bfa68acc511a2a3852755ced90d01327e0b280f1052931ce64f825f18e508ee11d82aa93eb3be44fa42698aa2328211dc2690475160628c85810be5300e1218241180515be2f18d111d5508ee069856f04753c361208c4c9d730b5475c4f0b88c636da784c2351b29340e1428d029e0f0ad42f64f05973a2e7c1938b988df7133c37d4f038352175271cc5af084a1742547ce39151e142c4a34e398a0e38e26f9c2c71be534be16382aa81e70b8c2f18d1101e634ba777c5a71ddd3c062d4860e81e7144c0794373889a0dca77fc4f903c9348e14c81e6846f08dc138457182ca0b6469143bf877e15c277ec5c10b8e15c275ec2df0906121c29c8ebc9df7120c24385389d73117475c4ee599fe2ee406c8ee49df309ec5154ef785763852771c0e51a3a31626efc12b025a06ba149c44f1bbd089e14982271dc53a1e7798e87135d3bd609f809903c93bce295852913353bc611a82729ddf10946db4eed859a0b445164eeb8b4a39ae2288e6a99b306bc66c81b49cd7145c2c085f08bef0b7473540a388a217dc2fa85110a2e028a262c4c509113ba62c185f09d1b184473b4e4b85b63a3269ccc6d1c9634e275ac2a51d693b9e27381b48407080c14a4ee58ae633e2101c2a51b2901e6101807899b300a466c4ee384e2054c0fe4ee184ce081a2bec23505550ede2be83b69dbf127c0f245878b0e15f470f40e58572039467f4d1b8582191467a8c3b1a3617b276ec2d516dd3b6e01b8bde9db31c0c31286869daf0b445b74e1f8a6a387a76ac0fd18c53b4e26685389da3124409d4ecf800a03b2766c2c51d3e17e2751cd6d1d453b2e129803304a13b2601381ac9d8f0b142c7844f0bf13b167518029049d227644e8a05050622b2761c18d172d3b0624f849b04a9319607e8c649d7f128428f4eb58c0e3ad275ec12f025a0822751c24f1d46053275dc4a50a3d3ae62cc86049d6f08bc2c4857f02e5376e2f38dda9d6b08041384eb381fa03e400b4eb19b5e3abe02d82069d5b113467c4e278bca389a6d7c20d040e13340bb4d4b858a16146d74c5b889a352a03cc07918b53aae22885f70a2203ca727c2e30202393a754c2b105c93a9e06c81149d4b04ac09882509ceb0b6c73a4c7185ba31c2751c24f0952094a0b5c2db02d5385e1178e169d43094415581330372075274fc251094a38f2717ce2f0555317e72581d684c70b5c334826282b30b44172415782b2055c62f4cf9884a33e274ecb6f12693a6e23181249d3316a413946c58d8a0b92739c22f1ce507fe16b852b03fd3a3623181010249311631287109867066463b4bbd89823a320c1c183188a2ef45cf41838306063c0cd8c329d2f0acc5c4c0e119fd03ce6fe80f30c19060e5c4818317213a562b9825087770eec2d0857f1c7d06565d68195171d38761608e1c98432e846028105184139761608e5c9d273a440cf8abe9d232adc0d18b2e9d1f2c540c58ab69d1b130c3074e8b854a0782744cb6503322c4a743c52d1545091e12382aa9d0b2e5c0cb8c3c9d0704245d54e81845e16a41384e6f9cde39fe02781029cfb052433a4e7b841a081c266805102ed36460db81af00a2364273cc02704a905ae07e816a9cef16a46fe43f5882a0fd273ac5af1ce70404139436586ca17b2733c22f1cb21a0c2f28e669c3b33fc5dc80d91c392fc62268bf09ce3113467c489d85120a0444e40a788ca0b8c0534e6f846203341274e6d856a17aa735c5b50c1d39a615982b11001399e117868305b2179c0b94e65899216da731c13d03c9368630885a91b4217d20bcc589028a0952053c179014e3882730c5270b263882359c45f0d65397e0988e349cbb17b468e8c3a982f10dc60b4e5b8bce07041554e59858605242c4825084c7098c0fe4e479c8e33fa72bc13d09f215cc33a4e55827a06ba729ccf50bd939461188d009c9b0b047268cfe9c9f16d41394e4d9a3a2ee2725c6670c91392604d8c6282eb016c0ba4e479a160b9235fc4ed03c505e60bc86bf00ae318a23cc47708f1029e05386bf1c8b016c0924e43854a0a6c5dd4e41854a0a6c1284e3f846615c271ec25104a638ee019814c9c7314244954e37846615fc6b24d5f8b4e357a71ac231002d1c26384867a9c6716242e74e1d8ae6095a2d9c5b31c3938c60b380b5041538be1ae835f03912eee6888bbb055538b60178be49c530b3c7144e2b827a06c2714c2cd12d9389e11982aa83d307a412b4e25855634440e084888027004c0814dcf9bfa373c3064e238dbe15e2710c46505c6183a70fc537091138762d884889c37070427b4e198a6a13da70bc2db0555385628385ec9c2305140db41738912168c0b982709c0308bc35a41e9854a07a22d1c5a30b5a12225dac22f17691bc62ed86f09b8312fc6e04d33857a34ca6bdc3291af5314616b8c5096d71154700468785721a1a35ac2c316d5185602186b48bbf0bac30a43b385d60eca275c5df09d5383e15e8d388c5b0b543164dfb858a37ea61dc2c10239032e02580ca824f13140934bf5806a30ea19ec035067906260c48bf48d6301243584bb7894e2eda5ecc03717b108160d582048ddf0d5c3774c19806e3062706c3a708d92fce22c83a117e51c1e160864519ea33fc3838bb89c17) (ReplayFast.packedGroup 6 0x5ec132865b0a82179c15485e30dda081c5078b35031207c45058ae2966b179c2f18adb03e6282c59046ed854e0a8c0d2827105521bb45078dbb0411283e03789629417132c2a146ed854e0a8c0d282710bc6282c0378059141e1bb45904a0b80de05ec0d282650cb607c415382a304e2026c18185e3141e282c22f83bf0e1e188c2ab83928cb7150415182a7162a12cc32d8271166e097c6c58c4102ba010c5948add0bc60d046dd8a0f16661bb62998a0a8cb715046b9865b16521b1e2678baa8cb7178c0658c411b0e07b412d83e11b7a2ccc36380bb15b909960d281ab02f604ac3658265165e2c5432d8b3709661bb459a85e71b7e36d459884c91aea2ccc2a58b2a8cb712cc3768b351b7e2cc45d58db31aea2cb45958df90a962ca42658b3284cb1b2c0d281ab02f6017c58e8b57167e2f24132825f1606196c08f8ae1070e2f5e0638b4a979306ac0d2817b0d96017c5ab8b3f16c62f242648baa97932c745b086c70cc22b8405e8b4a978717045b24bab8bce179409584ab09112d5e0d581a516ad2e9e0f6854296af2c742f382a90892179422182a3087a0a9c09584ab06821bec2448b6304e2132c12f820916c207c44b1405f8052179c2f2812b00be12ac24484cb0aa615342ab8b671b262d3202fc05f16ad2d0625884b3162d017e01485e70bca04ac2558489095a132402f8b0f8aa62c7c6ba85571631017e58785530aae017c6fc8b411aea2cea02fc05f1aea2d42587c5530dda2e9c2ab8b0e974f0d546d982fd16d20ddc2ab8b4e970f15345a14b578a9a154c5b38d750aae2d32587cb571aea2d22372cd730a8206245908c4f162d19561d384978a0e34d2239c2a51dc1100629586f087b70afc2848d3487b3127426184e8823719e433e864519ea1a5408d8bb887a305fc6e0415f8586340472d853c826f013c6ea41239ac6170c2df83db0246057c09b8c8082bf057c19083d1174606a463e43d197ae0cbc60e8b9682bf31fc09bc1a9183a2e8a091c15f07b6358c0bd831f093a16ec26185c30b7e2e1c5d1802b03561bbc17f8123198a333c00c8cb91942125c09b83d1021a30a41ec85a70802365c1b8835d199614e42a48ccc87b3378412d8c410cb219440fa80c1179104de66281111815048e2df85c307b62e1c5d186ef093a0c7c01582ff089a358c0d5815f02f616ec0918cd51976319c6528243092e04dc327854118820f6412d8c2d08e60f7c67c83b91cfd11ce2398de0826f04dc0fa81cf17962c3c66944738b7e170c23183d10dde0dc47988cd28247170c1ed85bf170e2e8c377849d1ac606ac0af817b0b760c8479b83211986048c0888c0882470c7c62a8243092e11cc5d1802b05fe0f0c0918ba688e704dc0fa81cf17862c3c66041238c9e19542a086e50af211cc1a286151846048c5f34ba7863e2e8c01582ff07a20dc42aa8cc0970f16fc2e183db063e1ba45c38bd7021a3a0a5c3cc29185a0cbc5eb8b8682bf0f6c18f849d0b76130c2e185bf053a17942f38b5d16f22d4c244832f064204ac0968ea5158a2d1c5898b2702be1ba412185af161609743b443db818e16fc2e1849d063e2e0c01a82ff05fa0f441ed836f174e2eac562810d089604845c34ba7822604245ae8c2d0242112a5d1cba3174e32ec1928cc4974f0ca41978cb897472eac5d3832117452e0e6078bab02222e0a607c113021e303a5c7ce8503162e3a6b1c49d0986358a79bcbd719253cd60bf8c7a8d4b006c3524f33807a1a960c3806487f31a941fc4d87897e361a798c55519493cbe0f680ca8827104c70249239e4e248a325c2d108ba192c0ac4eff88b23bfc62e4b8f82fe2e3a796cc67032e2eaa767c1911949003e0078ece9e57025c0f241e9858604f40f4446788ce34ac5dc4f2984463aa2793c2b5044614245fc8ea89e2f161478b4eeb8aba1b6c35e4e7d8c223ba46fe85111dd518261708608826b2f6409a80188ce7144427b458d8a2e16342fc45778bb606ec3398c50879331642bb83c89c330ae467f4c75856631d22c0c2c70b011ace0e28e18877f0b5c359423984720efa338c2b50ce1226e07a889a9897138462541818842107c519417d82fa060224dc49b1cf92f3e22c8bcf08d529c620c8421083e29c2792cc4519d13c8e28787f498eb0af463a49019c1e2402790c6451c153c7e1e982529e3b34742874f1b8c8a30ec03e82c303ce0a943834f19976e3902222c4d3091110ee222843b07bd3c5e16285f89dff3bfc3884bcf979e1ada78ac29f052e0942749c45905a235aa068c0d101d92f1e0958bc69d230b443784c4398863a4263ac2c1123929ae1dc8a6a982b08cc60a4c43833a3a4a5c8c5c704a52e365c68b9098730acc08e4bc7825e078a0acc2b502b12e760e781cd178d2e5624d849f04a1294620f841914a12e4e20f8419154d180622c86008303310c63a818117392e360cf819d030a2e520becc39172605f45c64c398326061c61c4f0f82563c3a789c095002d29ae1188a6a9e2316441284e2585863892787c12d035931de3228e0e973f0b742d8823690070acc15882b510051b562f1822f0da9095e152829b04ad2e465cf8c7703462e425cfc18b031a2e7a71acd111c6a0aaa77fc69508d91b1615a86c51cd92ffe5ce810f17fd004e22a83f0801b00340094d0b9c1e342c754456f85c615ba774c44f1dd1)))) (q (q (ReplayFast.packedGroup 6 0x2b1c6a78ac884db17942f184d104da16da191c5e70bc2155c2a98abb1bba2b0218ecc19006e0aa414e831c83bb12342478b69169e374c5a240b995ba1b3c6d6803d00ca006c05b8acc80ef2b8c05c8ad2805f2c7401e8b2f16c21b4432f8dad0d4a2b3c017868b097204ac25580a5187e2d5459f8bf707160f9c5708b0303ba015400d801d159e01dc579431d814a35fc0f341dd963a00f45978d8316c1017e5d58b2f09962d8418e8acf03ba017a18ecbab09962d8459782a9053a01f40f38dd30637153c5a5430f808e0c3c0da4073967e05ec032831f0652043c245807316a90c460898b54861f13845d542778bce179426242658226043c578426182262c6a114c5291311082678f848a83572c6458b8dd3163d05461fd85b680e70f54579404996aa0cac55e4047834a011c18f804902a206ac21f8073054e0a8c13785e50886178c22384070b6e13241048b8716510826193826480e72eac15382a304de17042d58b390bca178c2db85c1099201ca0d5c1510092011c18f81a5035605ec11482090886111c207848b1b660f0c1ea82611612041c57b4261853a0a9c12982a304de2d0413b8afb162e2bac591826107de09144de427784be09dc5838ae915fa123c12285610dce310213bc6570cba1aac13b83ef020e2bb213bc25f0bc2041c51389bd0b3a15d457a4209863e08242458afd020e2bb41ee85d284530544023831f0886111c69d815100a600a41548449054e111c09580c1017601ec00b80d703d712ac19e4151808e0c7c0a881eb07fa08a20f5c15100922eac26581eb04cb2cb42a68b5883d705445d584cb008e012419680c703132cac0adc54d169905460248047034a05ec0f5831f02b6122c1ff83d502a1056e15182a7031209c46f081eb02a32d0418f802905520a7415384ab09160bf46d983c304a6054404b81e71aea09941918b5102b62c3c58c8aef169e097c2b08de9048a1b9a132cb290aae2cea0f5c209167a0cb40638b3a831306245d5831f00520aa414e843d088e11dc1048b3d065a16b459d8de1091635d40f583df03ce162c0a84209864e0c8c0638b48831306242e08b4683130c8c2e0818883e707ac0f34189818e2d4a0adc48d091e2d3c6ba8b6880e715345bb4049808e06940d5817b163a2cbc0248b3f009612fc039815b04b6097c5b18bab08ee13245b086d10cbe1a2c0c48de117860c7c154829d087a111c5aa83211696122c6ba81eb07be079c2c58c1883130f84188838517ad056e15182a702b609c42d68baa82b72cfc5978b1d05520a8c0638b4b0176081c57081ef070e259a039c443054602ec092404983562cbc0d28b1d008e0c7c024807303e207bc5b0805915c101ce05d8b1d1606097415382a304de0aa410380bd018e01ca05ec5e70bc6282a024c1ab034a2c74023831f0bce0aa415185e3054e1ba45b1827104be012405d8207018e282c039cb4b15c22d841c48966809306ac59781a5163a07c40f78b61141e2b82023c1ab009201cc0238b3e80e701240d5817b04ca15040d28b1d165e35cc2f1804b097e032c6208d870da218540f6825b00e60f846de8b60808f01240d5817b04ca15040d28b1d165e011c58185e50bc602f457081ef008618540ad8d8b095a096c2018b62817b06ac0d28049165e05ec1328541163a179c2248443087a04ac5078b61097207c40ae80bd04be1bec5b140bd96c22cbc252805f8a922d7a023c5e70bc6011c1a2825d0da212b40ad8ba716c101261328d730a8206940bd82a3054e196c02f826f009212cc0c480bd068a179422185e3088e2b6402681f316121b1c57e8407009616dc36884c9160907ce5808443088e164c12f8df90812057457e81f1063a2c1205ec189096602f456c81f31612097c620815d15fa07c41a48059160907ce2f1827715fa012c0658d870da207b41f08dbd160902f625983448093069415382a300be09bc0bd82650cb635cc2f285e315f607cc5a08b1700921ac4187830d164a0f842db84c90dca2c8456d8385017a2c620f9c05f034a2bec15382a304de05ec132865b1bd60aa418d84cf09962c941048b2104c21bb41a4896303e62d5a18dcae500a6179c2f2812b091212a45918adf164a09842b0859d07c20fa418d834916352b962578b2515bf09dc376c10d1635017e02f84ad1755017e0bd81a504ca196c2a085e50bc61bb402f81891bd2096c0398adf099e100e20185b695bf35cc0bd85410da237a412d818908921794221843d0bc6111c56f85b7099202ec6a34adf87c20c3c05d8ade80e705ec13285411b1602ec572405f8dda05ec0d282650cb635cc15182a700e62c5c18783e1166a150c138805e8a87179c15482a30bc613246d58542966b1b945ab405f834a37845758b1702f6099432d805f0d9a363c6b98b251b962c6c037848b1b660f0c591848f0ac209142bc4073834a1bb40bd82650cb6379c01482a3054e04ac3638271175601cc575834104520ff40888b1a80e7132c5908de11a0a01cc0548adb03e60282376c6ed166a01bc3744b3582f60694132865b0a822f2405d8b349793069458b804516af02ec56d46ed82f60694132865b0a821bb405d8b35162e011456d4b358312012c56f4b0f9632012c59d46ed81761bb2507c06f00b11bb6376817b034a099432d8541161e062412f8ae48ddb0a9c15181a504e2) (q (ReplayFast.packedGroup 6 0xc6e1688f26861f0b5c5e7430d85a2180213bc2dd1d0109961598cee84c316e4306424d8d2a383205cc0b91c11082611782c318a507ce78e8e0e83e333d46e684f91e3507ae2b181dd8766388a0cfc21d1aa1063e1a58dcc831308bc38341879e421ae20adc6470d420f1a0a8c2c10c8a33d41b28c3a817334746e640a58ae60364726407780fa3972039c0c701822f1400c81cd1929019627684f10419012e23b8d888093097c0f8815c807b0afc28485ec805f0e9c1d08a64803b17942f3804909562eac01e804b005e2d2400e83c3165601945a580731b0a056a039c073081a044c55d40739632067c59d8df90a9a2d442648b4c80cb00bc01e8b2b00962d245d5804902a2130c2638b3b16a2225c58c401d805e00f40258b491756110c15182a7088e00745a581510986131c2028271021a044457f811315de378455d401d805e00f40258b49003a0194126811115dd019601e802f00922eac00e8edb047a012c5a48b4f091e062426584cd09922cec587806516a101c62d5840480bf1ae4675402f803a2f64017830106f20aa414e8dc2805f2eac02f84d109920c3c1a783510092310c038802f157d01c61878351069e310c5d5805f09a2132419d84ad09560124038832d0d9615040398b171686354c59440738d9635cc024807316662c5462780b880e70124365803f0d9e36b42a0804b0dca01cc59086a500ed01ce368826080e32adc2a68ac280bf0c3c1a7801d1db6355c025c01d1db60a74153804b069a01ca025c05f007a012c5a5405f803a3b6c14e82a706a618bc104404b807a017c5a7848f0095017e01e830c809700f45d5801d1db6012414e82a70ae6094c0f58b3b165615345a684cd09922c640258b50807b007476d829d054e00f4038805f1b660c7202fc05f014a2eac2648264814b01c402f84d5003a355c76d407180be12ac2f385e500e23614132407180be0994255803d1aee017c0388557165901c6255803d081a2eac264805f0092155c5948b15067a2cda032c5611b961a142bc405f807a01c41ab8b2f06aa2d5402f8b3f175612ac02485e70bca019458e8d850a9e2d82038c03d003a3b6c01b848b014a04dc038804d03b901960c28df90cc22d8c2648b6080bf0d040c7403d807a2eac032805f167e2ca426081f280cb00f418d8bab0996099201ec065175600f42f385e5095636142638c4304ca0cbc00e8b5f16c2374425b8ace80cb179c2f284ab007a36145d584c704ca2afa01ecbab095600f455b83230a9e2afc2608ac2807b0cbc5d58049003a01942ab854f007a2d845b38b21030e130c6e8834316ea006c6be8d7b07422d641a98277091500f65d584ad009200742f184c116be2c746e88acf003636a401e4065807e0cbc5d5801d0092178c5988b151ba22b3400d8349165e099418f80650c561504797853e869313045998e8f096d0d0e566866115a50cf60c68df8830f2ccc0c38b208663025c6a2432f975615442aa8547165e1304599431f80c2310a18ec3d504a502f60f680bc8623044c5ae403d830e00f45ea8f32861b171c5a94277885222da025c04b0d9106ae0c58de4811714b42958a6e80930c7c6a2831f091609dc024801d0066127c0a681ab01160c7c154829d0c5e0c341888ab916760cbc59e431186222aec1908abc86230c941948b4884ef007476d80a5853a0a9c2c58252809309dc0d5808b157e2cfc1948325009202945a54277811606ac13b831f061f0074154829d17b23514186c0971b8d09de6bc8abb06562cea0d5c1ab009a013c0ee41f38a9e2d0a0eec443054604920d5c31f061d022e18f808b03e6063e00e82768117063c02fc151003a017c5ec40018af21b7c37186170c6e0004045418f863e0cc419981dd035606840c7812b09560c4458a41ab860600742f38449088610f409584ab1db62eac24583110df608f426583c303560c345a68b5916ea0f4c5b985610af21b7c2a08da306862c12186c4ab0a8a153418641ab8356151459041dd86060c7c00e8edb0916162c0ee41f39756132c561831f02a22afc2a58abb003a2f6425582a9053a374c0f9430f803a2efa13bc053177d0546095849f04ed011e2f285e3099e054200ec047003a0c3c095803709560c440848afd0226043c59e8aed07aa35b218dc55716510c462f385e50889011e00e830f034e011c2f385e502562afc55b8ab909a61224252855315810076023801d061e069c55f8ab70bce178c2a68ed31585029614e82a7069a0292039c07309150296052848a80e70f5478f401d861e069c14e82a7003a01cc18f8329064a122c5aa8b4b014b0f4c1ea8253063901ce18781a7003a2cbc01f83030bce17942558d8516c20cf4346863100e6006c5678311014a0c6a19ec01d061e069c5d584d116c6179c2f284ab1b0a2d8462786b115c2047c5814073861e069c039401d861e05ec2f385e509620cac2558d85003a0cb62f385e11b7e0994186854d169a37745b3430d8bce17845988ddd165509962ab854b166500761878bab09a205bc0b685e70bca12ac6c2817b065612c43658d731b360f843678dad04ca044c00e4265865612c401f86cb1ae60c341c2838702122b8c08f8b04803b00fc032801b003a0cf407a8103065a033413280a515dd0cf619e8ad50d622b2219ec33d0d622d6c0528b50867b2c040528afe865b) (ReplayFast.packedGroup 6 0x4ac79a8c4c83f307e42958caf0b8a32b2257cc4704823002255c6030a8e11b20fcc12d025607e224ec5090f191206058820688e33b646e644478a360b1c5e343d787ae1df2221c76d0efa33bc3b7443d873e31a21f7cef90e150fa6096813105b604042d7827887cb139c2e943d78a521dba1e8c22519dd0e4e188876886d7160c67c434588c23bba190c2a7062309f4140876c854f002c00a813102560944127858b01d90a8e3db87b90f26192c3d8426f87360e42136c1651aa904260848b85021e2fba084c10702122dfa12ec20d1b32081a114c2c1074234d20fcc1af09721cca0fac22f0d06179400e84031be209420f7c2cf042a342a0e9c3050725073e0e28672839b0e140da41ab883211aa0d4c3bd01f610220cbc4191c0905ce15a8bf905c9054e0de815282bb06f469b8153840e343c31881e08277191467a8ee482730dac1b3410d88660fca066c64519ea382468385ea819707640ed82aa817b369c1ef408b87360f1202bc5f5086e182c68885a480ab11fc117848108ee05ca029cbd904a9014666b825f1901013e0198be0809b1164255401f803e17842f1861280930124284850711e501264ef850b11f9011e24c851e8073007401c8b0d159a074c5984039803a011c01c8b10808f073c0e68ad0807307445654025811608a44c0401f80922b140268b65004a007c5a386e9009d007e00e8b130922065c00f832b1b3e044c3668b5d0ca20142012c01d162601345b28491008e00e40248ac5032e2dec25780251b722d1c1958d9f0212043c3658b0b15f235cc0668e131b3500960268b7b0b9e2d9400e8b1300922b1459381ab0cb219440128c1f15f101360248ac5062201342e18b7a809b011c01c801d162601245628197003e179c15384470b922de45e8864f0a8206ac593812d098e312c0bb4047808e04e4023812d0bce179402680bc80a3057409d404d89620074589849100922b141958197003e367c089810f0d9a1b2c5ae8af90ca235cc5e88d9b16f20f841eb842a808f096c00e8b1300922b140cb801f05460a9c593827104de1ba40284039803a2c4c0248ac5032e007c15182a70072096c023804d164e09bc02e8051968e310432c865117a2044c5bc8b5d0b7605747688b64809b110c15180571c89011e15182a704e2016c139403980922b1401c805b009d00e600885e70892110c21e803916f601345a380470df612740a9404d964e12fc01c8b7b003a2c4c0248ac5032e007c2f285e302262d742de8b7917a2193c2a080cb068a2c2c02a83ff15ce16dc0fc84c916ed00e65938039003a2c4c0248ac5032e007c6c586590cbe19443458bd116f2014402e804d168d01460248ac5009f0424585404d958a30dc6e28b5c8093007458982a908860a8c153844716720644024804d00a2014c0278ae7040e2c9c5a38b0b04de07bc12e861516f6103c1f7896a80930a8c1538049021a07d40d485c31bde09c20fac01d1626090c2e48b7883530434024801d053a0a9c2e482510d82170c5bd85e7054e111c0d48c4b1ade2c9a0aec01d1626090c2de8b78821b2d9459c810d0aae2d4a09ccdb9168d04362a98d7516e101260248b271b7204b42f385e50886111c0868139080a13445c584890352054e25385d682732d745a38139021a00745898b39032209b45bd83e51e0622d2086cb5d021a2c2a09cc12d0bce179419380bd96ca131c24e848880932d7400e8b13167206440248b0b017a2d1c37983d10cb2194409c40bd9616097415182a702a609bc2f385e5017a133c0ae8123093a1e04244415d82a600745898b390322179c0d785d70e7236d205ecb0b02a62d7400e8b1316720644221844716f610241f486dd035e226a024cb390092196432e86510d5602f43748b7b097a097c2ea801d16261b741f0859d08e207d40608ad6817b2ce45ae80490cbe1a2c32c8651003a2c4c0c88b470a8605745bb8139189e02f209cc01d16260c841938b5316ca30d46ba8ad702722dc230ac01d10fa258c0918d908a87054c5ae844305460a9c2238271080a37840888af882bb054c2a14049803a2c4c0c88049168e12fc30a80bd81762b9a024c01d162606443748b7b097a097c024815d017a2dda330c0e10231196e152829b049d00de01b8bd911022f7a32bc08f1e2518de31b88cb0832232231bc41f082a233a30fca510c3d18c62528d98805f0ea4017462b973e387a30fca53082a296230bc41f127d16b628588008aef036467445759be6171c356456b8b262daa2a8c0b105be34da2a5c2b306a1151616b8533179d134e16f856a898b1164628440185ae1002261c0d919fd12e637e819102fe30ca25bc2d70aed12ce15e8b88895b074c0e68c988957187c2f644038552100a24fc3af01c60f22246c0b11c95111616a86f0887f0c74343440d8446101e775846e880700740f143fd81b201f408c43fb858a31aa1f3c2bd03a204721eec2bd1a710f4e2858d3287670e9c378438b856a38521c3c60d0b8238821c2c5cb0b8637f21bcc6111be50dae34986bc843f087c754435798ee1ae21aac39908d90d466968b88841f0b8c107434f8d7a11a21a6c469069734b4343431787360d6c18b43498b26304a1a1c39b06d50d06117832e867b053412a433b88a2352a197c585065b0b141294323845e0b7474c431f827a095218ecd2d08dd))) (q (ReplayFast.packedGroup 6 0xba42fc45799bda15e2325c69b0c862e222d9c2eb05d216ca30ac2e90c2918f6140871e8c2b0ad430a462f85d6056e070815b1d2d18ae1178e748c2b141c5f1436d8e021a4c1b6460b850a1c6a2fcced70a521a622fac79d05021e122d9c5070ce116be2838dcc8b4b0b142c28da08b4715cc67a8e6c83172eb40c58c82865b08bc196458d85d20bac31f4587858234d21e4c41f18b20f24381842d0d2a07e2201cb9d08050b2e270813d19e20b2c33a81c10afe00522bec5330de1151e705831d883e0c722a1cba1031631ea28ec11116f912ae33e86950cee33cc1688459095605ca258c0b10415123e72986d88913141c0b94473834a11ca059c48f0af1002e00580b282bb002c0ae405580160152243c00b0cad11f6005862a8887002c73e437b80163aca051c00b01450da60058368854f002c70f41318016161a097c00b1ccd04b600585b28257002c2d2411b8016168a039c00b1a0900e60058c48802f002c625401580161222008c0170017002c0968131002209c400a401185b60052005c12d001604ac25c85bf001604b40958011030a064461e401580160a24141877e802312c4005c073023600e4243847d025a002c0978011002a04c409585431a1207940f080eb052e0b1c15381af035a139c05d851d0a8e110c2df861304e2318c17f837b19f2040a2a3c12b1e1a30122a1c11b025a04ac6eb4073823600e40e5807286cb169c710432185ae33ea08dc73b0a861d2c3a3836506421cd438a82cf0236115c3a045438e7604bc2f082850e6e0b1470b82810e710d9611180728237150c39981f30e7e0ad436282e506ca391c6b4857302361d1406c84111ce21d0a2a1c2b50256072c03982e50cf23be438a44958a120e8467b41ff837607fa011c075092a008a29dc2cd1e4d05fe0bf8c828a2b0b0c36a44bf88a217e205ac1471cbd02ce05a80b3002e3acc784426b836a00a40d7426784d6099c155449d8ba2048c2eb449b876a34621bac2fd05fe0dbe1ba836f079a112a004c009000a040a239c0290c790c4644987ed11ae234c0fac3110d0d05c672582d91a1a06f41038d3703ea057414a817111221fac46a88d10936231a0b8c49d02e20a144468473111d12b622b84551185127644487e3115a22ac453849b88ae10641d0834c88e733ac35c8edb1df111c676d81e482e30a143ef415d85b206f410381710bc20b1c0ae857d1891057616385e105b206f46ac815c83eb0b0c0fa4461856635a2223c4610b4e1844170860a880712b45e043e985ba3ad2065c01d0195013e00e804e853f0a7c23943b3803a3a221b5c44f06d506a623181a8855311442c642a185420aa214ec29d08050a2e28a8e1a82af0b0477241298252055a113c28b044d0da616c8eb68597126424d40f3858e03ca154c2a91c85077e308829280e714ec097812b00e62f1c67882c707d204ac0f2807d178e1c8416387a71876025c32486930f2e1e8c1b4879a80e70c8429d812f025601cc0ef829703c2030410e82251e1e1cd20efc12f0262077c2f08d2e83bf12fc16183e880e713e4190853b08e201f403987a71cba1c82039c1df025e04c42f0844705561e5c16580730f4612741d987aa88e313e429d812f0256078416382c30f4e1c84238876c8a830b84155453b80721ccc1448754897f121c23e812f025607846ec8bc68047008c3298d70895f0acc723449d8ec614ac3d542a7854e1db21b2c45505820b946b48d6b0cf2046c20b864519ea1d0c39e8c3b05da0d9439f43e9850a0a9a188c6450d72065a153c2a702561ddc3bd8311093a1adc35c8cf307d21dd422a82db095e1df40398ef9059112be096813118ba164c138449d8622065c1f4877489070b3c79342a7854e08741908716854f0a9c1428718854f1cb4096813105020a9c38e829704e209dc2c985af0e5e192c39344438b8a377a1ebc6450d0d0e4e22b846a864304b409782df09010a8e22c860284c7176c0dd852b04c507e620f846a80e7178c1718d1080733c3c096812f007212fc05d820704160b8477d40399bbe139c01c85cb0b7e3c3c09680c703f201cc63982a307420ea43d742a385021e8a0fccddf007216fc27385c51e1e031c05d8487090604b4097813102560a541388f1505ba14ec0fc82a30f660e843d742a387520e7c3e241f98256006464d8c9d04860f5a039c12b0ea21e043c483a9084201ca01ccddf09ce3c3c096812f025602ec01c81f9097e081c14a8f15062107e66ef8f0f09ce00e405d80c7090e11f4096800b002a04c409581f90a3e148422885f507f60a5c156831101d609c42d485af0082300c22141f99bbe3c3c2738039025607e415183110c5e0952151cddf0b8604b409882db04e107e66ef8f0f09ce00e406380c10ba207e4091875683f317446ef84e71e1e11f400586ef05fe11341c0844119563ba40fc849d050214243d341f99dd2164c6ef84e718e238e409182a28073030423e800b0b7600e42c582fe807315cc09681311bfa3af425f80390bc207e414b827106230e4c188854083f3121c2418ebd0a76005400580eb025e04c409582ab05b60c843b487610f2214ac2574039890e120c75e853b097e11f428f82c900721d3c0fc875c807304bc098803906220aac16d87690a830a143bf44cf844632aa25fc4bf0e9e088c3b144bf842e08743aa44b1825a) (q (ReplayFast.packedGroup 6 0x3c2a072ca5713a6039442340598b6a0162354c48b03c911c651c89d3108e108421f409981323bd423846398c2618e422780bc8a83169c02c440b855e0d5a13cc1c103cd068e2f181bd0a8101662058e2100b2318a044c089045e09e20c5c1a303151a9e2c286ac848f007412346a581fe01cc6c6807a8d3b108420f8a728d330a0414289c28793038c1e445199e16146430d468d85ea0db228cc5190a260db2345c29113d119d615a8e928ce704f468481e50bde3902338c41f1551197e140828513791966163829286330c6410346538b0204aa304c12b0c11167e30885810c1a37f42cf82a68ca314b46ce464b8a32144c00a463d8b0a38021ecc5d107b2175a2d9c5b308e918be22b8a488c3b11b4695850e8347068c76141b38366171412a461989662a9a30ac281121117d616882cd145116762b0859d0d5617d22fccaa9077e2a52094c12d1bf9002e00581288007002c0014475801611d22fac00b0d5116ce005861c8b57002c30c4531837e0dea25dc5310bfa12ec1c6458d9ca21a0c08144ed8522279224ac2bf092912ae15d865487e30b4410e8ced18a10f9e0de8571052a149c04d826e8633034c18c43c585a20ac41df821519d90e5610e84ab033d0d5e10e82cf1ad50c6602d810285d70e64174c5331d210b9e16085871d2615247484291874214a4748415987420f6a09dc6430df20f9c6e6413989560562079c3571c19004e15a821d0789002e1ca85f90016045c17582e900261f2c22b80f302721f642ec869b06161adc208835506321efa09cc0f30b06002c00983950f96115c2fc87ad056616341d08139052235ac3df82230d5a1d7a079c013072a1eb409d87d08027002c07980130b4e388429382e70c7a1f02173c13b0026169c7108527001618f43ce401381e60b8c2fc800b05d60b9c2d986730d6e1ae435186450d3e1a1c1f887710f3e1f34140845500261e1c1f9859301ea304a079c0f30c96002c2768e21070e169c2d4862f0b56185422a87a089db002c29384ed068a040431e85f48c2b002c14086150f0513b6079864b0bb213b22d5c5f901e6192c16085d90016045c17582e906161a6c20884190df218bc70a87ba89db17e4005811705d60ba4276830b0b1a19c2276c5ab001503ce3088ee9089e110c30680f309da128c290464b8f520a043c785a91c42149c005863d0f9118be00585ab063317e416085d90016045c17582e90d360c6432186b70df2036461d846d177217b403e83970ae613e45f845b3801619cc70287cd02761e822d5c4550ca516362fc800b022e115c2c68cea87e30fc42fc4139872a002c09c850b09f21d7c163861a886b1ae47064395801611642fc82eb05d2339435c846d0bb6045c18583950cea10843ca82ed086a1e621cac00b08b217e417582e90bb6045c18583950c9a16860888ce8886b0e643ce43f181c2197a1cac5f90016045c17582e90bb6116421a436d8b56168400a413b801617e420f862e80170e543eb800b0f9e19641f8400b8f4a0e543eb864b0faa17e41b687bd089a0acc08b800b0cee19e4328813b0fa5002e1ca87d70f4a192c3ea82850ef2162c0ac82810b661e2c144875b045e1d2410a82590eca365400582950cbb070c1bd464b86da1ef43d283950fae0b4432585830d5a3ca43ad464b8cee33cc1ca87d70cba1e921b6c7a50bf20acc1ca87d705a20a143bc836d0faa178432582e51e520874140875b0eca1a0c3c5464b872a1f5c3d285f906da1f5415981170cee19e432886450fa633fc204c0d906d50db61ca87d70f4a0b4414287790a0e0db40b9807d081116ce3d282850ef20a043c58289045e1d242c586b487e31e942fc82b3072a1f5c2ed811705d60ba432543198bf2045c17582e906310e563d283950faa18442d987bd0f8e18342938dfd07360fc22d9c3950faa3a343c584511a9609ec3bc43f18b661f4c3e385930d161f3c20a83f08097012c6f1468b872a1f543d2844f1a961de4746827b0f151a16765837a8b630b742d8860e8b670e543ea84238c22083a204c223043a08943ad87651a521d221fcce21076a1194631842308110e561ca85270f8e17e41fc845b0fa616cc3c5810106460d143bc8ee30f9d16ce14087a487f31f1c3d285f90bb2045c17582e705d21a6c34e85b30c86188c3de838d073e1ed41768e0b0f9d0e563e38e210b26169c3e9845b072a0fe429680f50eca02c463143958bf2176408b82eb05ce0ba422d869d07f2188c07a8e4907290fe62fc85d9022e0bac17382e907f1182e2318073024917e6395860b08321ca42fc87310b4e1c9471085270c7b0e8431e4675883e1e7a339c41f08321f32338c4190f8516362c686b882730ba41d381391c1918f667586970c79197e17583c68cbb3b5c3e3465988be1f1a211c40f0846016232bc2e30b6a39ca30ac3a70c29194e22b87c28c7b0b9c174845707190dc62f083b506e2186a2fcc7230bf21c92305c7250c160e84395460b8c161ca4391872b08de1c9439586b71a62194c04d8e4b0c79194e17382e908ae0e3a1b6c2e906da3c1a310c0ad01520042305c7230c4203dc38f80f50e561c942fc87310646182a2fcc3a10bf11886395845505ce0bac1f986210d7611aa328c2eb05d2176c22e869a87e30bac17382e908b60e3435383f086330c64704464f9cc20e322fcc45f05ce) (ReplayFast.packedGroup 6 0xf1622b83550d7233d432286b71a6233cc1ad8e0f19d23a5c47688eb0e9a036c7488eff19ca12ec783852f0ace177c23a41ef878a07bc42d885d0ff6085433a41ef83de1b021e2c2cf1006115c1758d6b042a201414083c5084a126c48741eb802618ec0f5899f133a203c22c85470d6211b20f5c1eb102e11a477f828505b604042c98c13100d07ae22b83550d7233d432286b706b60f8408b8ce91d2e1a1c06d81eb12ba0a04315896e8c7718ec367885b10ba19d422c821908da1f9435c8cf51e0e39b414284f90ae637dc40f46cf850a1b3c2a386b108da11644f5862b0502288a358c2850d7233d4783828109f23c6c4f186b113711b3e4f4862b0d8f0a04510463b88ae0d6c17583550d6e1ae467a8289050a18ec43587ed10523c1c72b8e6c8c770a1467a864507c2045c6748e9701b60a0430b81eb8bb23c1c736869b0a1a07aa30bc9f90c5628ba050c8e3133a07cc40740138142004c4ce880f0a8e265c1fc85ab8502259a009c3650a4e16ac009885a8b570acc2d586790cfa191434a8ce9022211ba2d5c2cf069f087417240a188ae0d6c1aa86b70d721b0c698864519ea189c1a783650a4e0e341c880450c2e11a46748c3901ba036c04080a10c7616ac2d787668c2f0d9c2b1c19f0a970a0441a4469850220221e2c617127e152c23442fb859e1b72174c42301ca118c2b182e90d8e262a174c2e905f61fe442683c510a50bee17d8a850dca249a17dc2b3059e115c2368d6b0d6e085467983bf125d0ba617d884d05d2214a17dc2cf05f61a46159845706ad158e21180e50ac61b3c348845706aa1ae432286e3050a201c373c2810c562022371ce0f19d23a5c06c836b11c91b3e36786e30ff62174372c2b1042a3a4a371c1ef1272116423686b90c8a33a474b80d906d624c2367c2cf08ae0bac1aa86b90d86191431386cf100a1b7610a8ea88d9f07bc6748e9701b20dac49f46c1880224e22b1c42301ca118c2b186c105f61a4235dc54b03f11a46407899f08b211b435c864519d23a5c06c836b132d0bee17d840110b90bee142836708b227ac10e82fb095e038454d45638846158c072410b8216188e74b868712ad158e22b83550d72191435b8cf30ac607746748e9701b20dac2beced7134d158e22b82eb050a0d9c41484678c5610be140883686cf0acc1ab41dd9dae205a085c285100d0396072810b1476063e41e8a4d022b0b042838655085e063a085c0e508ae045408581dd14860f6c48941dd88ae118c1f0830306ce0f0c1da842503ba0d6c4228a63123a383c3218cf31a621b3a1b3c4570d76107c348430386b6115c23185a706ca149c1aa86b70d7234c4322838d06060d9c22b8623108a05643fa411588ae25cc4be819d1015042e07281151076042c208841f147a0ed468c89fd067e29142998444867f33ac35c86450d0e0cfc4e3410b9486115c234834d0d6e1ae44e38cf30c8a382c51e810b067f162c21283b508c6169c1b2805d080a0c5419f85d2822b0f8408a841f08ce15f40eec5d906b6115c1aa86b70d7233cc3228cf5077e211c08b8dcd17723824343869b0a1a158c06d81dc8afb15f453146bb8afa295a233c41106b6115c23185a706ca149c1aa86b70d7234c467a838d060610141da8a550b5e20fa08ac35b08ae118c1f084690d6e33cc69881150d760ed421286cf108e0f0c1ad84668d9f0b5c2998605071a164c62b446788ae0d3408b84690d7233d432286b719e60efc53185d91c12119c6e6830b01b6158c24981dc8d77045422b869188d21ae432286b719e60efc367411588ae11a435b8d3106b6118c2d38365069e029c2938391071a026c1818c6301ea04541b3c3b51a91045623486b90d220454422850706cd045623486bb0c821ae467a834d0b5e274452a8a0701c204541418061185e22ba330cf231089188e63a8e0f1712245a2fbc2e30126023405b860a869f118c2fb8e4b0a4e1b72085c3bf1489039607289730802108c52240e5884603944bf89750a7e14a4222810b12c1039621180e50802211a072c4230a7e1984296810b01ca0f74200891e8217115c0808e4b013602fc05d8391184e2e94311810b069d19862008a4e81cb0b1c21184630cc20a4c072841f0802295a072c423058e0a4c22b84690d72191434886e308020392371cdfb09f22f4a330c45706aa1adc35c8cf30c8a0efc34389d314120bec52b866100fa0a0c33988b08dbf03844e5457d85ae15f223ac50d08e91b7604d83908d4b188435246bf807a2a4a2dacc7502390fe608085b507f1150e2948444833b0b0432a41858a8606740c2419b83363132187c52b061d068635f853c832706840c98c6e8723115c1c846bf83821afa36cc4991dbd10de15280d71b1906366f1818c86030c0478c427991b21c1c3f6418d84f214f2038c439086e01c20bfc17f031a066461e417f82fe31ba28ecbff02261472368c13d1c8234220c2c185172d07860f384a503c112ae22b84aa85770aec15c88448d9f295c4238e0b14c51b361d38400830f061c0fc46cb8b0a0cbc7658d6c8d93036432d405d876a101402e8db685f710941dd83b51d8e0bec325831300e11b1e14889948d830b44167899e8c730384544438f88ae0d6c1cc838e8a33108c16383b5052618e428c46b1876a109468c42fb858e160c1b5861b0d5a0bea355c4250d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac35b86b919e634c4316844b074e0a3c4ff444b88b2106423586b71a6233cc35c844b074e0a3c41e444b88b2106423586b919ea191435b8d3119e6383c343844b01620e9c14785af122a057409789d08897116420c846b0d721adc6988cf3074e10041478974888f116442083a71c1a100407986b912f2246467a82df016216bc69b8a5b0a4e05742228a02887f3abc2c6428f8bb60d6c2948d1316de0e341f5828f0c7d0676513819d106110ee526850f12290f5e03480c8868b115419fc457153d0cde1d4846e83d70a1421d402f89b6018c19b4013802600bc19f80b11c96125c00980b11c960cfc017834503d6111c25541eb8162392c1eb81eb059a28644818159142107ae0f582b308ae0e846b582230502240a1ebc2df01623a6c07f80fb1c9606f401c8daf1a1210ec343827b0c8a017c5084345867e004c16f80b11d3603fc07d8e4b005e1164142847107ae10fc1a281f9052229f21ebc2d1052207aa075cd2d19d5033e2f082d9037a0b1c34180cf01d50cfe009802f10760cfc2238a4505be02c47258e9b01f603fc1eb843f09dd0cfe017883b0026290c16f80b11c963a6c07d80ff0896291451d84690a8e0cfc51e444b87ae112a28cc687138d0d1635c86451d2e0d12277c83b148a244c51e84590b3912ae1408a1a892f0a044164471837a00e46d78d0908750f5e4fe82d508b206f469b80391b5e149c6848603138e0f5c385444b9486244c0ac8a3a87a709b443843039a5600f20c7c50b044616ca017c3a7005e004c0588e4b031e108c181880305020e8c38384570c3a0f4c41a43a3921a241422b8496860702c463180ff1c960b7c0de85f71b5e3424140830308ae0d5435c864519ea0e8c34386a487470e2c4e04303944220bc4dc8ed90715063e009802f0846063c22b83550d7233d418180b118c603fc72582df037a17dc6d78d09074609f41e2c81b0b5e27420c7c423031d0e8e50389ff095626ca18ec143036d028622b8459149d00be1d38013014200bc16f80b11d36392c1d183c5063a10fe2f08463076a10942278583089602f478b84a309de14821e2c6fd078a20dc29d886a878b383c0f98645145e19e433a43a38162392c22c82d108da1ae436186450c4e0e8c1e282811e521fca1e2ce9719d2383c06c828106d6241a017c2df01623a6c07f80fb1c9606f469b80391b5e149c684802f0162392c0de82df1d3603ec07f80391b5e342437940a1874e004c21f80a1108e247c1e2850b01e6021c29786488143004c21f80b11c96116423686b70d7233cc32280a108e2383c76e883c88e302c4725845908da1ae432280a10d6e33cc76e8914887f0b7c0588e9b01fe03ec72581bd1a6e00e46d785271a120e9c72586e9108e274c238843f0d0e109c20f86450c9a295c35c87050a3233ac3494707944207cc417431d850211d418e8a248dfb0a0448746fb920e3a5c3f943a388b23a4423685270d72134c32282a505360a1414083a30c3a383c41a43a38fe6243438388ee805f3a441cb83a3019201bc01746f3850220dc51189c308ae0d2c1aa46ef80de0322376c6b907211ba622c844508da20ac1a589b28dcb0a043f945b38562342c14685b28dc70b4479446dd84da3b32367cd09113d1b060b2806f1dcd1ac63f9850f10691a961c588348d2720f42d78a4c8ceb0b3479443c5878a211a336ce0f123e3a5c49f46538d0e383c47e463b8d0e383c47f46358d2a19b224ac52d042e1252109c2d302aa084a2efc457127116ce707808718bd06c603581b08b3b07e469684b28acf254c343880c8627002c0fe4071862601c2297c6930c69143621f895c82eb13340ba44ff80d6032224fc8091c1e237223ac8371c1e243a1c8c45706a909261cc839080b3040402c42478492091a20ac6110ca507fe10b81fe82b3115c0ac4389856234fa15dc415093d0abe15782ba85e706f414a426d85b209b202ac2d900a9015e3088056805f0a1414089b48027004c01784ff071211d400982f30742262c5418395150910ee14089b6868b0a0450942f38742262c54182cf043a067c33c8645109a3c9c49385f70d8a15cc21385a7035212bc70580d914fa10ec1a282f30d4913fe1c484750026108c1d0898b109a2a1425dc2b308b20fc21c4c3a7002507ee00581fd071207ea24dc3a1107911d6009846987420e9c51d43c59c1e247a1b3c4ff0a1a1672042c29112a9020661d8dcd010a020427f850d0b650ba643587ed100a20dc4148e6d027a08bc1618e9484331fb4402863d106d07be10e8488824f04f46aa816d03410396707868711e10286480882a80270ba407280130142049c142828112a618ac4b24127824e2a14541867508b2086410a846d1172249c35c8cf51e0e39b414284f90ae637dc4ec412788ae049c23686b70d8633cc31383bf05f624ba093c45708da1adc35c8cf3077e0a241428a93117e278409e8ef910a5028600982e901ca02844c9828112ca0fe44c683c90c56254a050c01305d2039416780a1024e07ae4938f271505049e22b8127056a0d5a093c457059e24b415882151ad5028600982e901ca17dc23180a108ae213454182850a8e276453e83b50b4e0d942c58425080a132c6f18e63024e174a050c46d0d86189c0cf836710a1004e07282e907c2004c0f581ef0142115c1aa86b919ea0f1440a850f0fdd) (q (ReplayFast.packedGroup 6 0x218c3488a9c81cb022477c408181d2033c00980e501e6115420c846b0d72191435b86a301020b1413c8e0f1d1a20ac07b8611052637f42b5883e84f302041628455083211ac35c869f0fea09340ef89168103115420c846b0d7233d432280811c1e143c422408188aa106423586b919ea191435b86a31a621d4c3fa891d022e17646e68e09187605441b180db061610ec1d882790102193c1fb408186120c1c040427981ea0fb4631809b071d03ce48c8841051e383a072c0e9019e004c13c80f308aa106423586b90c8a039440d8e8d067309f4415427984f2115420c846b0d72191467a80e50cc109e6420891903e6296a10fc65510b5052632986870092373208ac933153a07cc42b40e981d20524067801305c6015c08a8455083211ac35b86b91a6233d419c80f704f20b8c2f1821f037a02c421f421f85c6015c16180a7067e04f410f40578586178c30885851bf616042898056867f045422a841908d61ae467a8339050622bc2d787e2867320ac2d78a0684f3318c04d80bf08d21a4c61282490a4e0e1a08ac841022a296a10fce6f0359052607480cf002603cc22a841908d61adc35c86a30c8a33d40a480f704f2184432c8dfd0b260fd413e89ca829326cc343882a81d3087c06780130672033c2d2841908aa11ac35c8cf5045e0b0c2f18e17011206fc0748149108a141c74a85e882931a7c126812d14a903a611780e9049d04b667a86451c39022609e808881d303a4073837b0c42318a044c5e30586385c0df82dd045e396c0a48147025a0dec710808918c50ce642081150b4a296a188c16d1aa904561d3811485d320442d789aa81e703cc147c6450dda292210fc0cf043e115420c846b0d72191467a8e8d04f1087e0678013043d09e61e286871dee2112126c3af01c20f1a10fc9cd01e619343828e8d1dee296a10cc8570d0e27920cec8630d0e27c2079c8410d0e2732067c0cf051e004c0ce80f30432065c35c8645050211d2079c013051e033c0ce80f308aa106423586b90d8633d4313821f100a143c17d886b102e1784126822f058a385c0e182890fda16143428d94849b0a14414421f819e0a3c009819d01e6115420c846b0d72191431d866d19d20364196828f08aa106423586b90c8a033c7078cf50716252a079c865128a0cfc079419d833a1a6410c8455083210bc10f846b0d72191414482810b0a0ff4450421f88d61ae41448281096a28ba10cc2811451067610f824d08aa1064117825b03960a2413c821908d61ae4322819c84f311ac14486b919ea08f40e582e908d61ae432282c319d20364127813d04f10936432824d088e2aca126c24d07322a7a126c22f0a8e2aa42c586b50512234a10fc24d043e115420c846b0d72191419c80b105e60a24188433992be1a1c40b424d93e6219434386450d720e4454f421f859e087c22a841908d61b0c313828510520acc1a7421f850a27ca067c28f043e033c126833885d70e2c475424d8832381c3618627061a1664168824d1e52381c35c864505a22f3c29386fb0fe6162c67480d905d6127c269830f854a0a6c12942eb85d62412126c4191c0e1b0c31382d11e5208bc20c8e070d7219141868593061e09342f082c50b0a0d0476580d919d21fbc5da865d1c2d093622c88030522195449b421f819e0a3c009821f08b209341688f290c29087e19c828f0026116412682d10d9a087c1a685a11e521ffa1a6c4590c8a10d210fc2d1061a381c2c986b90c8a0d34136852f0ffe087c3f3452f9c1e0a2443a419d99d203641a040cf86720a3c009819d019e14bc20c830d0b32381c35c864505a22f3c293830f05121544404887d0b0a0ff2126c24d0cf914be1d38e910802149c2a8828112d5033e0ce8339051e004c29784191c0e1ae432286b719e608bc1618289098a161431e83411d96036467480cf0fb914be2f086cd051218f43418882833b0a3c009852f05a211640ce8419061a2f3c2cc85270a9a0e9c200855112dd067622c8281033914be19c828f002615dc29745318a622ed22bbc5b30832381c35c864505a22f3c293822f05860c3c144861d027a15c41278577102918762a88886861f106418745eb99e613122d9c4590a9914be22c852f0a9b0ad432a452f85222a7225accf5056a39b42f6857309f237dc78d87e086cf0a4447a4339851e004c1b38285096a10641868599067214bc15882b30fe114be1688bcf0a4e0c342c984591ad20a2411188ef10da0e9c2008cc911b50ce619c82b30a430a4440f433985a210645e78527061a1664144833910321f7c2b883a70802201a19cc45908320b446b48289061a2f3c2938e070d7a1a3c35c86450d6e33cc674810f0a42154419c86cd0c450ce62cc8583098a25342938593083215c41f28951074e153419c45218522223225ac28509d90d9e147801306ce1064142868b1c0e1ae424bccf507150d9e1b38399050a27921b3c4591dfe11b474884b50d7233d4142877313e20ad414085ed06ce17aa196c58f06590f9621483e488e3079c0f282a5037e04fc225c37b04e50d364738e0f10210a3e009828f19c6211c52e819708320e9c07986b9069a247c3228cf513a616bc53184470b0a28241fe828311610ff609e86d107fa0952223c5e105860b6c1178e171cb606fc2c28e591d96046c1bd8c12851f004c22c84470832) (ReplayFast.packedGroup 6 0xe3c1c88d3f04c6287a1c8caa30a5a15741cf82ed14f50cfe11188691026098c4194301860211446a5833e87170eac377433f8602114423282230bc2184421184431bfa183473580ef099204ac6f1835d0be20f042de8c6301761472180c301039f093419f8451039e0b6c1c582c5045e3c5c6ed834f8a2e0d3a0ffc0b102ca0a5464f84b1038a34920e7c24d067e114474682db044639a42f08343059e3ca433b86790cd2191433281ff0136392c0e7838b1d2e0b141178f1709f20e3c2c78ea0871f2ab469f8a9687173a341a4433f9cd23a3419f8a9083a70e7c0e941ff83fe194455141cf90d2073c22e886086c70f8c2d8435587020bdc1af8010869f1614117811b0db9073e43483f11025028e17086111cd60d3c051829906aa0a9c0e7801486ab18442bd8d64869f11fc29b8608869b28b469f8a1e86930a1415889f71a7e279a1a1c2b1135e34fc4cd433f9a7e2a02180c24d05270a0450b424d85260a1447d832d058a0d842f0822f1c2e0d0416d824d06010cb6140890a85270a4c196833f044e0a0450f433f850220ca196c5a5065a089c14289e6865b0a144124293831e0a4c434430b8d420f2a184c2a5060f08cc12e42eb8bde3a7a174c225044621da16ec22714950a4e2d6880110b2088c65f428f8a560874657427985ba3c020bac2dd1aaa304c0ba860e8493089410e8884819b0b0406640a5827a342436880a50cb5089e28580871c1e12141a14127899636e41054049833a07ac16280f30102049c22a804901ee18440ef8dfd0b26065c35b86a307ea0a0451e4049824e06740f582c5009203cc04089fd105a0acc0cb86b90c8a2e240ef8a1283d7049c04081eb044e0a045214227832e1ae467a8645033a0204140883b1876373403e84f9051e398c14188a483d702040248127032e1ae467a8645033a28644fe882d1cda33a42b980d90512095444c813d0d02240a093c0490102004c093419d80920204009819d044e07ac4e3422783ea0a1441d421f8b26089a0cec21f147d01260798e8d01e6178c040801304f2065c35c86c319ea189c02488511076067401e819f0ff21a0c4064049802602040798279032e1b0c31380490526290c14488bd0b52057c136824885271ae467a80e5051e1ae467a86c30c4e1a040cf82890b520f4c470428f807a244a024c013010203cc13c81970d72191434386c30c4e33d44e389df1e0e01240cf82890ace0a3c4454279951609e44ed815f1252056453f415f8b52388413b84cd045e0b742f1815e84f30a1451f40f3810203cc52284ab01e60204429808101e6004c5468279148a065c15986b90c8a33fc34380d90c720cb44f04279948a106422a8a9308d61ae43618cf50c4e1afc140819f051224bc50d8995051e22fa079c0f30102004c093815113fa02041488a1082a3106416a85990c01049e0a88a3e81e709e420c80f30bc2020416d8127058a08bc70b8447049a13bc36583490619049e04081970d6e1ae46798645024e0a141688b6f13b109e60408013147e0a4453f424d9d8e163c2788251019633f2096c44f0b1e3b32079c013010209e40cb86b719e618b436186270d7233d4322841901e604b412689fc81e721445218e970d0e33a41688f2905122a1c4ef80d9125a03cc45e412d99ea1914262803d049a20ec0938973122608bc34182c3003a04b213cca8b147e0b4414283951e4e276c4c78929025e0542126c2d102723c1c2a48bce849324b417d8992843f0a144ed419d850a20720a8c281142905260e18010824f146441d41158c861a8c5b5410b8a5a084a074c9ff060a27ea067c2c305b608bc60d8ecb04a2396c72c8247023614c2040c0cf0216184408a80e90102004c0a48e8d0c1a149c0938419074e142c20641499d1a1b9208ac10b01d2020406780130c223a3408a81970d72191470786871d2e0a0447786af120d045630a8e0f0c8a1ae414083911439042e0748081019e004c085811508aa106423586b919ea0a0435885a91c42149c23586b919ea200c14086b10d6e34c410f83a7049219541ab82890136205464f87ea822b1ffc431850f0e061a5408a410b81d20204067801302a2065c35c864510060a047078cf5021606740a483a305d609dc0b28497051221e20cec45506ad05460a88115872204520a8c6b90c8a33d4707838b1285042e3228e0f0732054449b40e98026033c04080e9033a115420c846b0d7219143088659049a0b8c2cf80570215093622a8285074e0d5c14082b305c63a3402b881884330b8c18c8c62833b0b8c74680570cbd049e140883081d3020406785e3002603a422a841908d61ae43228219033a0b0c09381bd1c2e152c0de8c3900fa0a0414486ce824f0b0c22a841908d61b0c31382e3049a205414485630fd616a40938e20849b115420c846b0d721a7c32282b3049a33a406c83a705120d5c44380f31349067622a841908d61adc35c86451a6206741d3828904f20a4c42d83e70fd50a4e3438891051f02c4179427984f22054205882684f30acc1ab850c843311542a641ef8586385a0cec19d050a209a0cec6b90c8a1a1c14089c081e7162c18f40e98bc60b8c07481bd0162318c103805b0b1a03cc35c8391153a086468e838a81e7191467a838b033903a6079845701d20d52079ca9d13320b3c0f740e9874e1ae467a82e90716))) (q (ReplayFast.packedGroup 6 0x38434a8197154d07a60af84650bc6169c1b2805d03d107ee6758a9880e707ac03981fb059e087417d8d510cfa1a54180826f049a115479387fe86030c4c180846a85f7200c431885b05ca359c21841fb80e611942f182cf0b4e0d94401805d03f608742f1846506ca169c02e826f1ad2115c79387fa84df107c79387fc83f7200c167821d10be107c6b4845710b501ce167807303f60c4c13782fa8627115422b8f27126509be167826f06030bb4180426f859e09ba185c62118c10c0620c8421124509ae20f826a85f70b3c0c3826b04df0874230426b88323c9c49d41fb859e08740fd821585da085422a84571539085616782b305ca19f434a8d69032e108453a41fb85660b9433c86451726118422a8619128501ce23285e3059e169c1b2805d03f603b4038821508ae01cc0d4c2cf01c2087425740739e4e24c2038c3650b4e0eac21381a904d6318c07f848705e201cc1af8c61038e0e04038853c84d70bc4310421585660b3c0c38215043a35a210ac4211e4e24820fdc5e308ca169c1b2805d0c5607a60b784570d8d05be35d82b305262a6202ecc5b05da109402e83151c0501fe07c8a6a8043008403f86a7009101fe03f804902de114478b880509f2085417d885d0cf60e842968d1682df012415982cf03f6085417d84af060219dc33e80d901c233cc34a819706d607a203fc4bb058a161402484bf09f21164167821d07e22fcc1374021804201fc135886b08ce21940cb82810d7205bc41b426b809201fc010826b0c2614fc145830b05d20f0c159821d033e19dc33e8cf30d2a065c0f4430b859e0874180c2b305ca12bc33e80e10d2a33ac54d41bf837e3182174c4630b16109435583b505da1a342e680ff1a86101216ec58b0772039c5c8866e856f182c039840f077a1882135c26b155e162c0678281145d09ae74b864505021ae430b8197156501fe01084bb072a11640f5809710b60efc388869503f20a2442f87eb0b161b42010c2cf0042012415b807f04d50ade40287fb0a662f3c210841f0fee0bb43fe426b9e4e21aa010c8030092008413583f103f709ac149893880430b3c10a84af01b6008403fc2fb0bd619da010c2fb0cfa1a540cb82cf042a12bc07086790c8a30e403f80210cee19a467980d90376045c0f4862b02ba2abc5128a9b0bb21b140b98457068e124c2b2850103f635aa0f4c2cf0bf22a7c176845714ee10846b44111979e0a8c0888f2481cb33d473685731e0e13e432280e519d230e443e80d900fa07a2158c45705270e841ab426f85621fea135c4590bbd099679388f4849b200c6b4424985c6015a0b7c5a3019d05762c58eac829f11441fd40d382ca0b642d48b9f193e33446648271054e02ac05780d309ca09ac00840ed9bc611dc693406d8c1a16fc710406989e60f3a030c06d00d20042014c0ed00c21a9c03080ed0d5a025c28d81e5095205741638d0f0aea186c29f8e8701de05bc014814f00de1aa20b7c16f0222044c5c0416f981a043c5d4415d80c20de4076c0ed00c20574223889c81af035c310812481db05740308585063e1ad43688231012603b43578ec70b1e19cc35a80390466019c325816f185d073e124897b043622b20aec061039e09344e780b102ba0a4a126c1cf1a060184058815c839f073c1268293139d09360e78d028477184416385e105c611946fe84150a26070411d80b703cd08ae1858646839f073c115897b139e290442180df022e14ac16b85db1c32190c6798d311496117c1ad839b04de0e34302869b01360fac7258a588457073c115821d050a209413289e6847f14fc14741cf839e3a3453041cf9d1a073a115c28512b5087e2438354839f0a144fb4061839e246c11f82c5039e0adc5308843057a087c1158a05065a292c030846306e2294c5c48c451db901865308451149614a478b85170a22281416f80b11086296407b85991d721c2c38685850c8a19042598a53113a093469085391cca366412e84c1054a174c0da832f08220184753424d88a20fec5028a5901ee093400680091c62040c72f80e7065d093661885c118560bb420d8a368457087c0e7823f10860b142f08e17038a0b745208451069e3c5a10fc1cf047e0adc42182bd022e29844bd821703760b5c29583dd1482114478b84f91496117c10f8a05049a198c36b8c6d03aa020c03f84b70642314437b855b045a08ac3878383092219ac2758312843f3c5c27c8a6112f60b5c0dd82c50bc208bc16d85851d42087c33142b7856e028c19642b7839e210c11f897b07ba0cec520423f839e273c11f8292817b10941da80bc847f073c4e7823f05d2290405181ff060108fe0e789cf0526073c7468a6112f63bcc29f8e8d14c2292c22f89cf1086037c08b8217056e30040778583195a08fc25b432d839e0ba4520421f8bb633cc3348347043e17fa180c28711590ba616e8842852709f450242639a42134a126c45f0a66176c67986691a7a0d1a0e7c1cf065a098c12681cf125639a449a80a3129233bc0ff82e884c7073c73488e9043a0a4c0e7826312160934495833b04f623ea131c1cf11d20874734826305272524677893484c70a142d288fa839f39a40e7826305020d32131c263039e0934051829284c7073c734824d06020a4c2288e2904460d247948f170cee19e433d84f9067e191436d8e970686) (q (ReplayFast.packedGroup 6 0x3b40c0841f00e220fc52a84f9045103b602480070492020c22b83650a4e057c053846b0d7a1b6c1d0810701da13e42c38407043601cc45740ed8492020c1d083650a4e057c04b8e6300e203b4072c54701c903b645480ed1465041e1b2852702be029c08384f9080e086c03987e2820f0d9429380971cc601c43f1883901db086c04ec4db0abd020e41e8a4d148e151c70583a90c9a28c43828b6d00e1018e083884480a7065c317846a80170d440fc4007809211940f480070c560c8c13b802104f2018c07c80ed023e05b4243810b0a7a162c27a825918c20dea003c1e90092001c076841900a6042c2c58259025a04dc4228a4d140e247408b8c75032e0e8429682d30376085c35b86b9080e19a4322850509fa36740fe811d19fe027404180db001617741168346826f03b420c8107032e1adc35c8cf505da1a8c698845501ea1a0448a8911074214b4087c305021a0e32085c455032e1ae43228cf5021e211452a84b31239014e0f4800701da042c0298a4d140e247445781970a5a18d410940538b16041c0cb80530d7104b66318a6b0c41042e22a81970d6e1ae43348cf5021e2934503891d021622ba087c107030e00f448b40ed9492296c24a8918800f07a4053804906ca03b40388007021e318c2a080bb0399043e2d3846506ca178c02e810f02f204b403582fe825b169c23283650bc60174107848b0365043e6b68027028606b2003c1e9000e03965038283115d001e0f485a708ca0d9402485e300ba03b40388181014e0b8c072821b025a03fc08f80fb000e121c18a829b021d04b6631854101760e145c6400786ca03fc18a80fb01fe121c08f85a706ca11941718007054a043e63082b7021e00ac5c683850a39043e1718247026e05f41c28182820f20f424a87f481cb229c24a886e810b0514788407997fa043c5cd400788ca0b8c2f182ab010a01e427a8c5b18c607240038ea280e704f40d7806d1b620b2a031c5a902e9009600b802501e6211c03182ed107a20e4210854480c7211c41f841f0a8a20f202bc46305d2179c1ae8c5a804b005c02b8063009201cc2288f1709f2009429683a119d6085c775406380ae005c0314085889238ba031c04900c601ce16b853307421bc2031ca6308ae184c29f852d074205646668587123e0eac06280c709f2398c51c8bb300c622c2029c6451c1203640294057802e012452782d70a5610045e783a9083e28c41768a46804b1a9c48f4017802e00944038025002e255467586b90c8a188c02b8281129a0fe44ac828910f60acc08e807d0d6e34c41d08457033a11941718e8d0b5209e44ae852702b2161c46d84f905da11c477a89510532074c139809b037e0dea02bc025002e257c00b8085004b005c0ce802500ae0b3c00b842300e6208c308821d08aa207c2b783a1055a35aa039c017004a015c21182cf088606a410e89e313da115c20c846080af015c00b8827056a0ac440f4057802e015c039819f0cfa1a540cb8ceb13c901ce15989f113d211541494057802e0094167804f00ae08740cf84af0cfa038434a8ceb13c5015e4f4845702dd013e23285e300970ed462d835d0b4e0d94212853d09961012012c025002e012c4148459103e0efc38886950356208a025c82908b2012c40f83bf0e221a540fc882080970ed42128d1905022062012c017056612ec15889ea804302b476a40178092008400b86e71022115420c802500962054140846b10121ae40af8cf5007a1fba012c6e71022203c0ee8d610861005e01081eb002e013c137804b004a1ae43228ce91b9201cc0af80e1134a0564472404f88ca162c027832304ee16a413c807f01fa13340ba84870a7a096427a830b06f5013e221824d042a16ac22b828112de0e841ed828901ca2372012c46b1c0a115c4cc4017802e09bc02b86b70d7233cc3228ce91b923a5c2be40178b1614fc10f822f019e009420880570d72191467a8ce901b20d0460d82550c260a6c0278f0709f213dc17a83cd17b2046c00b85ce809f26c4148899c804b162c10f80cf045e00942f082c51d8e0aa41a0812d1c2e0944288816b023603c402785d2804b162c10f8613020e12741cb83ab004a3a444c4421f8b560a041488970820f0acc2c5824d00ae1ae43228cf5023a33a403e80d905da095403f810700fe113416d82fb1e0e13e460b821f01fa049217dc9b1061a164c6aa84730191041e15980570d72191408e807d19ea113404d80ad020e0d5427c8f06820f015c35c864519d21adc35189b1133a261c4d58459060a0e7408383f3086618a2039c07304df106420f89a0849b106421082ed1305035653580e701aa19ba0f5c02103d501ce10a864500e633a210ac6b9072616aa0f5c62b03d6191435c8ceb0b5507ae67480d902ba01ce14080e112d1015e703846b08ae267a010c0730041012e16282e30b0a184402b804a80e701cc124807303d30b142c28611009717cc306856f009501ce0f5807303d20854126819f0cfa1a540cb8ceb10ad09362f1846506ca169c02e8215059e08740cf81730cfa13e434a8ceb00e221541268848842b025c0528215033e19f434a819719d60a24461424d883a0cda10ac5e308ca0d942d3805d059e08740cf84af02e619f407084f90d2a33ac0388a6708420cda0f4c15f0a9607a415982cf043a12bc172867d042a) (ReplayFast.packedGroup 6 0x53c16f857f00a20a8400784d3034e149c33f817b06c2025427f8023072e00aa00bc4e509c2139c11e80070162009c0a7817b06c20b7c1dd8e9b01fe03ec02182a1090e050c27f84d304ba0e5c293802b08de008c35c85c90c8a095406c80250142005a012ce9119d210ba00bc0251c12005c41f402b83023a4434e4023994a319c5f48cd317960744011401d800a08f400380270162053c16f802b008601742eb85cf082210ac2c9806f071604140db81b500fa023c2db801d02ce00442b68073024a1bd422980d908d61ae4322811900a60c34217407382420df202ec02b0b1215fc02e8169054216dc00a85d5085601bc0b385e7071606dc047824b1c6901760da81af00de122a021c0b105be3a6c07f80fb0c1600b62438072805701ac18e400f8416081c26082a0800b08f400380a5004e08f400382df016200ac0168e9b001e03a400282a50536040a007c23d000e02c416f8027005600b409284531d36053c2eb85cf082201c423586b900ba13440bb8bd9001e0952016c02d008600246b6810e808702c416f80ff01f6121c039860b1b5e0a9414d8eca805b175c2e783ff00e20024072402b847a001c0588027029e0b7c0f6857301ea16ec2e4802d00563a6c30f8b93083217d4135402b81ea010c11e800703da0b7c013814f016215cc07a85bb0b9200b401580090c6e35b45f2810d0cb639ea015c23d000e02c4013814f05be03fc07d848700e6182c068802b030900b60168e9b022d00b6016804380b6356a016c043018200b45c140f58afe162411e80070162009c16f80f51d36047420886370baa16dc268817f03ee062a08ec23d000e02c416f80f51d3615cc013814f022f04b409b828900a5017611e8007040e0a9414d805d022d03d611e80070b1202c416f80f500b605dc266811d0012353c0a6865b0419047611e800701ea016c0bb84cd01620b7c08e829b04190476013823d000e03d402d80fb090e0b7c05880730c1600ac5c5811d0ba904de63a81370d7211ac216845908ae02840ad8a9a826f191467a8b8917720a2452a412d81ee019463a8b8901c208aa08ec23d000e02c416f8eb101920a945ec8bf5049d045e32280f700ca31d45c440f5847a001c05882df023a045c07a411d847a37fc00341178b1208f400380b1004e0b7c08b85d506da07141034117847a001c16f80b101f603fc24380730c161624013814f082208f40038eb1054a00ac02e80c901ee01941cb8c7506a211ba002c211026e05dc002800f021f2f9412a4103972a38f2074c4dd0d120d4c2e840e59ada0cf2068c41f00cb039446040478b1215fc2dc80e8804f08f400380b1014a009c117862b00aa31940238465064609dc2d4827901f2059429a83e9090e0da436a8c61055a0dec03280c917b239e2032c33b072e0eac21585d309d23b0406c8a7108de1ae43228cff00a60a2407b4047845e029430982c508a23c5c0ff82ea804f034411e800701620474631833b014a0b7c02880650a3e3aec02380271c823ac2068c23d000e047435980b118c6043c08b85bf0b8a1384272812d002a08cc1dd8e3f0012040c0688baf04a5045e0588c63004e04ac71082a70afe0eec11c85d302062ebc08b402782f238440138d6c821f08f400382df016204746318eb10536029407a8c6305be0eec6af80ff01f60a9c17c810e826f137c26e84c70421047611e80070c26114416f8f170a2e02c41848585058a02941758ecb023a3042096c5bf09c208e400a411d86fe0e2a08bc2df0bc6042c1558c63070e10ac5c882011bc23b9a08ac14d05d6390418340fd81fa080a087c1491b5d04360c58be5171d03f60b2829501fa03e40e181070021042e152822f0431041e0a18ec90cb504160b484e3036903de3f587e502b21f6a07ac0091d4603b6152831881d30a9c71040e5919a056443940a581620b7c0de82c30aa2025c713815280a3019475f404397d22f2c66b8c8100a201d402184bd1b4a058a040c1bd05863602039c1c318c101c623d84770b6d01760c5817f1c763b1202bc70b077d005e00b87f4804b247452a859d1089005e18181f88007000c4594007802e001c4a78025101601744be807312fe184c22c818712ee162c03888df019e258402b815112f101c6038897c80e7202c02e897d00e2237c04b815f014a2584141887e80e305644ba405d901611443538d4b11be25fc15e89750a520e8467584450d72258432284c3068100960408972800f0094003801700ba01c440d823b13a20b044e48457074214b467581870d6e1ae435e89cb1a621a8c3228cf50d1e113467f8157139a039417689c5060a0cd41c68105021901c6478805d139212544e884231d1a18442b78443103627344d98dfd055a272c07b8593022a2e2202ec081138d0096003801713a61314388869519d62722003c025002e001a029c8450fea20fc420803d1a56104a003c0070092057c039807100ba014c072c419010710841768a3480a7020c02e80530d7a1a3c35b86a31a620bb417b812d01ea0394501889513f603a41d0802e81cb115c1d0852d050622ac08788a2810727fc14188a680bb11942f183650b4e0172038c00700e6057c12480710c3e020c02986b90c8a03b41d080e514020a0c45440ed949a382c523408390560a0c3f1407382be029c0394071800e0924024808308ae)))) (q (q (ReplayFast.packedGroup 6 0x4c006841f0d0e191435c81fb009e1164236803d0121013e01b8052807b0bb40244013850a0124027803d08b2003400982b90832016c02f836b05da0364033805480bf020c024405b819a33fc3218cf3083e280476e8a4680271064009404f850a0124025803d08b2003402786870c8a1ae4031404f800e123430f404b801a012c142801380262102025c4190019004e009841f0842039441f403d801a012420f8421050a00dc01e8a56801b013c22c804b001a09f4052404f801a013c34386450d7211ac14280370141013e01b827d106d0036006845900960124006800705b200dc0ff804f016206f42a882071a42347c6cc8edb1e55013e14280490fea126c41e87e308de019429482210d7a0eac36d809d1071003602780070d0e191435c846b091a00dc006404f806e001c423828903fe1fb2025c34b08d500f61768a38800f001c142804b000e25d401e880a809700dc079804f000e012c262805b0e221a54142849b08de1084072405b88b21314388869503f20a1441f405399d62a92027c007050a00dc00388470d0e191402f8a4e80971a1c2f58642807b03ac3434037800a01c404d805b009600dc030803d009e056414088ee809f014c027403d80b6026c038804b006e012403080b118c600ac725837b01a2065c35c8cf5007a1fc4039854705ee23da030c04b05020a244e080d3112100de024805b0056012c038809b05c2025c0de80b118c6028c05e8037072e0e841d480c913aa0e2c03080f91d6100de02580d5006e115c14089b8806f02c40de82e1040e012402582b501aa151c2a8846d1a6a1ae427c8cf51cda0a042b980371375035605880c3851205c205ec28905021f7c179881881470a24140889105e6270204dc05b05c2012c03889d1009202c44e4881b08ae0e840ac8ceb0b0e061c47886b909f2272c2a881bd19ea081c5dc8573006d01c602d80a30091016e0258006809f09944f4404b850a012411e804b0d0e191435c804f0146016c1e4807f089a19343828dcd09f21acc06f8e4d0ae607d46758a49017a1aaa02dcceb1499013e02586870c8a1ae40fa804900b6026c027807081370f2434386450d7201fe6758a4680c711b4176806680b7012c34386450d7207d46758a4d08462922025c28500920b8c02580b1014600ac631849b107a0abc422845702b20f2469a87f5107e13e404b8551037a0174359853703ca081c06a805b02ee3bd40a080111b0a04ac11c404b88ca01242f1880b00fe21141e4883f00c6026c02588408137012441e852d01c6026c06180e585da20e2071c0490672035603e8c6305ee0dea03fc5fb0c2201fa068c00511f205644f240418176010203fc07f108e206c73b8338819b1b7c06f80e3107d00de68d82990d6600dc17a83cd1b0a3bf46b240c3882e023c34b8392815f153c09c40ab812e146c1638d0e814b0a14415409588ca09e2048c3a1075229b201bc44d0056025c68d8ef9019a076c1dc8037175e3532047c45b03a50206003895a80ff08f4003407d812206fa039c3a111e901c66758a4880cf0ea41d08a3080cb1fd440d81350fc5017602e81311c410176098826080ab337c67f4053859a26e2028c2d50c5a0a8c2948a48804715fc01140258bc60b8472882c303460b0c0de8097005602040f381e1004a0042023c5a904d900b61d583d68057070c055835f011e01ea012c0af06110016024823d000e0294002401d85a20442002c0050091003622c8344800b08f4003800500aa02c42c582df05ee014400e8c630216003401580250c1a38dc153808502f22ebc6a7402588ca178c2c580b105ee0154016801105ba0ee407380d505360dcc176817906ea0094064402d975e38c404282a70c0e0eda015c23d000e3ac45ec8e40803b0b7c2c580b105ee014400e80550c26011c01582a5046203b4103812502ce1104008848700f500ae16f858b01620bdc02880550056039c176825504a60a6c103820d17b6014a015c0b100562ebc016402b85be376c1298251048e070c008806700550146058822f00fe3194016c02d0021011e02384d3054a0a6c028404781d2014a00ec2df0b1602c417b85e1058a1abc76381df0552011c18481150556070c00880671c6200746a0405585ee010a029c6890b9d014671e810300e238ca023c23105b900ae718801d0a71008e2c48022804f030403d402585be081c14a8c63034a378412a4023808e0a9c306401d82d213840da4005800a0122004c43917d900160138005047a001c0588c6305be38dc30682a71cee083c0048d6d02f202940858eb105363a8a002c23d000e0014117801d1b2a047c07e401d804e08f4003800500aa18ac097814f0046009400e802b085613a42c483d8805702c4315812f075600ac02883591d9e0102028c0b101923cb404a808f0b860dec061401d8c3e089400e402b9c5a08140644025804e053c11e8007000a04bc31582df004601541178c6501620ecc0128191005610ac1ec85690b122eec1258df5002d00ae1d58bd90082005a012cca703322f646264023895a019407b863708d631d41a8401d8c3e2e4c20c81390ce1005e00b81930329005e653819b1741001611e8007014a08f40038027000a007427384e1002e10ac01185d10b6e00940d38e4104c5009669084b08047139c21584e509c208f400380b1004e) (q (ReplayFast.packedGroup 6 0x42a02bcdb9007a015c79583ad008e328202bc47317b602da027c00f0052184c01d8d1f007a349c039804f0096026c28484ce8097040c75580f4807700a4309800f007a154402584b10aa200a43098057007632ba027c0cd009e034201dc0730c26026c11185090076155c03d409b821a0a1407a407b999a0ddc670400f8052003c29380010aa212c402bc00100e6015c0b2807b0a5201fc07b853b010501ee02680550a7604d2039c035012203ec1c4805080af007c29480a50512015200fc07f051201ca007c01f001e00c2027c085087a02f201fccaf002e00fa002c53f0052184c03f8005051e018a020c3ad008e333201fc157009a0a3c07a40318052184c29f8caf002e0124018803f009a002c07a403f845e0b6c16180cf1cb639642bf811b06223892018c6130a7e32bc00b804902de04f4018821d02b6018c027815500ce0fbc5b74031806a033402a807f00c23be402b4017842e088c030400f8052184c058800f0aa232bc105803f0446088401a80cd00aa01fc018813b02ca33cc76e8138801f00a401e861305be02c468f8d21013600fc693801704020a8400781270082031c05b80c5044600ea020c041044600d403f8509073e332a020ccab04d2329a00bc2df0162347c690809b007e010400b403f809a03d406880f7007e05bc0bf845f02f9010668f8d2101620b7c1038d8509e6030403d84730052349c309803d0082137401884db1909010606380c101620b7c03582950c160104201839f00fe0a04041401781620b7c1038db91a3e00a401e86131a42026c693801709aa137414a816f0076088c40181691742324c17283250e1100ee01a80cd00fe0b04284839f091e156200bcdb9016207b401e801701920eb41b080b7018a2eb466d8bcd17d600ec0e8801b8036357403a86e10c6503162a98cc10aa60cac5d840b79742324c1958ca68063038c03980a502f6200c6774017803e03140188ba305fe0bf41e683d506e60484535848702ce053400b817b1841026e0de82c304ba054c19881e280b7021418281188093184c024404b82d6148c1d68047199501260b68cae808f0e7c1d2814e80873c140218c8b06663232021c3290656328a01ec01f016e010c023803d021e060434182850091011e08780b70086060c09f804b050a012414480470135012e014805b0636012a0c1c281021d02de01480b683030a0409f40b780b6060405b810f059e067c793867903e200f20c0c049050a043a0bfc509001505f61688dcd02e61be41128cf318ba180c2c9852719920392005c00b007f00a407d400b81a203f416885fb00160ad4168870b0e260624313829b033e0b94112815701620a540be403b807600fc5f3417d814207c4072417b81c6088c072416f81ea03f614080fc816b0b0c1558e35016a024c0b741778a0e01c20bac4371a4505be14c8e8a80030004743416d8002073a014c001005105ae0008a8e82d300047764163800222720adc0011c510566000875882af00044744155800226b20a8c00110cd053e0008a80829300044b64145800220ca0a1c001137d04fe0008a0c827300045024137800228aa09ac001145904c60008a52825f00044d1412d80022aaa092c0011559047600089408233000443041178002296208ac001156104460008a40821f000451b410d800223ea085c00113b9041600089ee820700044e740ff800227da07ec001121503ee000894681ef000449a40f58002246a079c001127903ae00088ce81d3000444740e780022212072c00110ed038e00088ac81ab000446a40d180022002066c001108502f60008868816f000442540af8002213a055c0011049029600088d68147000446540a180021fa204ec0011175026e00088b681230004550408580022162041c001143d01fe0008a4a80e70004462407180022642033c0011025019600089a880c700044cd4061800225ea02fc00113cd016e0008a7880ab0004530405380022a42028c0011569013e00089ae809b00044a4404b800229ea024c00113ad010e0008984807b000449240378d8200dc021803d0db20bf201ec03d02ca06d2021c571006e04fc0f2816502c212640d8403d81760bca01bc0b705e500d60008a5e805f16441178145010a095415684c2803b17942f380148027055463c400d852e2f72005c0011d3a2522003c00113e900165518001800a00f422c8013005e001c000800b091a00d400689c913660e842a1400b801a00da000c013007a116401782c1001601241b0800d000e10640cb804d0d6e1ae4284850309f633cc3228cf5008633fc61d8bb90aa20374293801d0bfa1dac2cb8595000100be01e800d005e1a2c4e8402f807a11640098049001a001c0558043057a002c017848d00960e842948291088a26ca025c9c913c60b441118409095d00be01e800d005e106401bc4ed139900be009803d08b2001c02480ab00860af4005800d006e11ac35b86bd0d8633cc34786270dc627244e589cd00a20e844d982ed03fe27144448305005d010e006836711e100f6006803713a6003401b800705121a640ff8892806b0b9c057801c8027003440d800d006e1484414400d8026012c024800d0822001c20c842101be39342b9803d089a0bb402783b507be00d4021404f850a28d201ec01300963b8c34386450d720a1403f40138096) (ReplayFast.packedGroup 6 0x184c00380010a7e3384005c613003e000429f8555195d00260038097001a0eac17184650016003c27c8f2b01323b6c176838b01de047c00480ad02ea035a007c2b50bda02e438280df0c4e067c040400b82be025c005838b02c5002e00380a708ca0b8c2f180a9015a02ec05a81c105de04ac307853d098238ac0b14007803a003c0038023009a002c04d4023800e007416f80b1001a15440de8d1f1a4212046cc829d00460bcc3418025050a03fa012c2b5050a017c1e880e88047009c140813501060a1476b814303e21c2a00ec00f000e0b7c058800d00aa03d40de80cd003a04e4002807f1dba1c2c67a85af0222025c016838b1b5d007600780f501620bcc071855105be06f424084cd000e347c00e86830075003e0068509057e001c007822300461a0405c8f270e02036414682d10cce0754099824101fe038412a858b0249008e0078007017a0e24042400f819a00340f9868102221c0c312800f1c1604c2007c00705da0012003c0b1001e0094011802b000e03f2015c025001e00ac142814280570a040074023804a003c00680230056051413d80aa80571a047938703059a189434381428047003c111800d0a120ad4015868101723c9c38080d9051a199c0118ca904a900ae0078025004f0a040a24025801a003c15a80b118c602542938027010a00940688223011602bc015837b005e00d414480a0805f0a1405540278162318c014809508ca178c16f8025004e0b2414f802f055500de1768010805f0fa463840278162318c006800f012a0094013802b06f600d4017828901c900d60b28107052900be006800f012a0094013850901720a2407080d300220bb40514027805205ac6e680b90e06038406f86250512009c01780d3031e0272017c0f301ca0594017847c804f0434085802700bd009605880c3001f00340588c6300fe03340078111005600d404a837b0a4e00dc14a80e3007203d4012803b850e040a01cc2c10a12088467b839f05e2043a01bc029006a025429a80b118c6003c088802b06f6033400681bd040203d402580330a1204a405c814b0d9100d600680cd001e044401a80f50096142405c80d901c204c401b805d061d00de066800d001e044401a80f50a1202e4070813101b2012c0588c6305be134c758853502f20a9c0958c14806b04e4012801584fa040a007c0cd001a01fc0588507044e02e407a80df037a040c28a8006801b003c0148035001a00543608038802b00a401b400d805200d40aa800d0c2608fc028400d805205540078015006a003401d806f005216a4167815105660b9433c86451d2e04b421482ed07ca2edc28e403b805200d401cc28901a900de1408136804f021c013403384ee184a013c507062e16ba010c47902c1007e30980010a7e333200cc5e30112095c0f74011801e0014008801900be0a1403f401980fe057c00f80f701a63c9c167806280230014008801900b200f40108095062a003c013839f012a149c73b85c50076322464580c702262e62013c00505c611945de85a9012a00840138bdb006602c40698c6309d203e401b817b044a088407a403780721b62019cdb1002e06840f28299011a024c225402784e203c414c82350902005c01c818c802f005c07a821d02ad006e02580cc8023001400c803d073e008404a83150022010c0638c89192a0c9c64b4011800a16a42e980591cee00a404a800f05c6178c00880b107d201740118c63040e099c1648171044a045c08182bb026100462d485d3004200a404a82e308ca178c1b1816d003601ac0088037004e13cc29e8477099a35540194037838e03c4266853c80230dec7788010804f02a4013403384e209d466c8299046a0dec01c862100fa0584238401b836e06d4253848b00d2361200cc005004239dc2e58037003212347258e4f02da02a405d82351a9a06da00cc037000a39dc2e585c7007a0e7c2d48095085600641828117043a089403280d301d500661e1800500420c5412d84650bc617ec01e8019007e32dc6588cb50ac2135c26c801a803329a40028021062a08f40208cb1196a154c12282431966301c00c86310066149413a4041800a11942f1803f86de0eb201bc0051cee172c2e3803d073e008404a83150a4e16a412d800f0bf600dc21583c3007632346488c8f09ae15842cd86eb1b1e02cc12283d517f500ee1cf805b060a1b4c08b8285023a033c08240378cae0fe472580ef017602fc03c400f800a00a401e8091073e00340108035012a0c540078037022a195c1fc8e4b020203bc05d80bf021100de2d48e7704b600f42fd83e1060a106c64585c70b9610ac1e18c8d1922323c26b84d90ac20a1400dc5790b35003e0148035002a089406980d4801b00a409b82810069001e63182e30bc606f46808eb11a1217dc0764005801e00a401e8613000e000429f803f00820124002839f199a0ddc0064015806a08740aa400d8516025c0148613195e00f4670800d1e56154c0a08cdd17b6321c09184e119ce005412f823702860a1409c40078052184c007803d03da0b7c058803b1a3e348402781bd040e09746dc805700360eb40238ccb0aa6331c26e80370c2601140038034808b0eb40238ccb00f6141c088401b839600f41b080971e5611cc5ed80c517d632f45e68bad008a006a03dc3ad008e332c039c507050a))) (q (q (ReplayFast.packedGroup 4 0x140008007001a057c005c02f00e60022002c001000e003401481110a0e00140058011012a058425080cd0172036406f80190205004617180290272029c00880cb03b212940b08e2100da169c00a81470462342431080e318c639fc5c64011814e0044009806d035d004e01480208023029c01480e30022128c0b0401180da12e2002c0050017033400680010222141c03b400583ca003400081110a0e001c00880cc80030004066800b1e56001409e810304fa04e40068ee3006e04c2002c001019a00340038097000a018403f852d00163cac0098e090c8619a4071816d00760b0c04481e7027206e416986fe8027033406f81031cc602240b1401180c202e406f81031cc60224071816d0272029c009400b801a000406684f90172036407080df0262040c01b858b063e058a002c00d0002033416080550052001c030800d00fe00141df83ab0e16002c729400180020a1405582c3001a001c033821d012e0ad4014808519de02f4008818d08fe13342608dcf0066051413f8e550141004604a80268003000400e8011050a0a040a1401d801a001c04b800909f23cac0008e6302c602240024009856a17b405c800f0e0a0364313819f05020a240a4820901cd0006006800700520eac0048613003a13e400780010a7e2ddc018401d8052) (ReplayFast.packedGroup 3 0x55c0068f27001a001c00081570d021c0c31287010cce142415a8017051a056c0eb808700e23a5c01b812e800b0014003800d00123c9c315815a80130034002800101a2001c0ab82cf002e00a46a881730cf205ac3228e091c1603640ae80f2800b003400280070002006c284800f005d001604d8001800a0004003800d001201840888055019a0b0468a845f00fd00260008007001a002400680070002002c1678001001a00a40028613000e122411f80528013019c0bb8008801708740bb8012800b003400280070022056c00584f902e6004e10e800900cd002e0068007000200140058011014e058c1658e548023)) (q (ReplayFast.packedGroup 2 0x18400080f5001a005c03f852d019a0f7408880f50a1202e436980e1073e04c4176810e800700340058009059e00140038001002e00a46a881731e4e122433b867902d6056408e8d310c8a3a5c70485b501e6037406d82ed01ee00f4296808f00ea027c001400b8002034400684830013001c03380070002) (ReplayFast.packedGroup 0 0x3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23115 : (runProg 6 (evenMask 217) (s23115,get4 s23115 0) p23115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23115 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5097 u78 78) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1187,(R Z5656 u96 96),Z1187,Z1187⟩,⟨Z2234,(R Z7234 u88 88),Z2234,Z2234⟩,(R Z3234 u64 64)⟩,⟨⟨Z256,Z5330,Z256,Z256⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5791 u103 103) u112 112),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2512 113),(R Z7617 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),(R Z5443 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6268,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2743,Z3877⟩,⟨⟨Z992,(R Z5543 u103 103),Z992,Z992⟩,⟨Z1974,Z6760,Z1974,Z1974⟩,(R u124 Z2983 124),Z4474⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5120 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 Z1214 56),(R Z5685 u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u12 Z2260 12),(R (R Z7342 u64 64) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3333⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z5362,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1490 93),(R (R Z5830 u103 103) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R (R Z7666 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5466,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1823,Z6436,Z1823,Z1823⟩,(R Z2783 u120 120),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z1008,Z5566,Z1008,Z1008⟩,⟨(R u56 Z2038 56),(R (R Z6828 u64 64) u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u124 Z3028 124),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5142 u78 78) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u28 Z1321 28),(R (R Z5720 u96 96) u112 112),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2319 109),(R Z7504 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5390 u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1510 29),Z6012,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2602 113),(R Z7790 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨Z922,(R Z5494 u112 112),Z922,Z922⟩,⟨(R u98 Z1848 98),Z6584,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z2838 u103 103) u120 120),(R Z4282 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z5596,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2133 u97 97),(R Z6974 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3084 124),(R Z4623 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5178 u78 78) u112 112),Z141,Z141⟩,⟨(R u28 Z1370 28),(R (R Z5746 u96 96) u112 112),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2420 109),Z7544,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3506⟩,⟨⟨(R u12 Z472 12),Z5422,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1594 93),Z6148,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2663 124),(R Z7845 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3843⟩,⟨⟨Z960,(R Z5521 u96 96),Z960,Z960⟩,⟨Z1924,Z6660,Z1924,Z1924⟩,(R u49 Z2895 49),Z4374⟩,⟨⟨(R Z1142 u88 88),Z5624,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z7091,Z2189,Z2189⟩,(R u109 (R u93 Z3141 93) 109),(R Z5076 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5103 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u88 88),(R Z5662 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2238,(R Z7264 u64 64),Z2238,Z2238⟩,Z3259⟩,⟨⟨(R Z269 u8 8),(R Z5341 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5801,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7652 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3647⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5448,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1783,Z6288,Z1783,Z1783⟩,(R u56 Z2749 56),Z3881⟩,⟨⟨Z996,Z5550,Z996,Z996⟩,⟨Z1987,(R Z6794 u88 88),Z1987,Z1987⟩,(R u124 Z2987 124),(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5126 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z5697,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 Z2282 124),(R Z7376 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3341⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5366 u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u93 Z1497 93),Z5842,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R Z7680 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5475,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1827,(R Z6460 u88 88),Z1827,Z1827⟩,(R u56 Z2795 56),(R Z4167 u78 78)⟩,⟨⟨Z1025,(R Z5572 u112 112),Z1025,Z1025⟩,⟨(R u56 Z2047 56),Z6865,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3032 124),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5149 u78 78) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1350,(R (R Z5726 u96 96) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2325 109),(R Z7509 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5397,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6040,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2612 113),Z7810,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3773⟩,⟨⟨Z927,(R Z5502 u112 112),Z927,Z927⟩,⟨Z1853,Z6604,Z1853,Z1853⟩,(R u56 Z2844 56),(R Z4295 u112 112)⟩,⟨⟨Z1091,(R (R Z5600 u96 96) u103 103),Z1091,Z1091⟩,⟨(R Z2159 u46 46),(R Z7015 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3092 124),(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5186 u78 78) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1402,(R Z5762 u103 103),Z1402,Z1402⟩,⟨(R (R Z2457 u16 16) u46 46),Z7553,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3536⟩,⟨⟨Z505,(R Z5426 u112 112),Z505,Z505⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6172,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2677 u120 120),Z3850⟩,⟨⟨Z969,Z5525,Z969,Z969⟩,⟨(R (R Z1946 u34 34) u46 46),Z6680,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R u113 Z2921 113),Z4422⟩,⟨⟨Z1146,(R Z5630 u103 103),Z1146,Z1146⟩,⟨Z2199,(R Z7157 u64 64),Z2199,Z2199⟩,(R (R Z3179 u46 46) u64 64),(R (R Z5083 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5109 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,(R Z5672 u103 103),Z1200,Z1200⟩,⟨Z2242,Z7285,Z2242,Z2242⟩,(R u124 Z3291 124)⟩,⟨⟨Z283,Z5350,Z283,Z283⟩,⟨(R u29 Z1476 29),(R Z5810 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2526 49),(R Z7658 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5454 u96 96),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1791,Z6384,Z1791,Z1791⟩,Z2768,Z3885⟩,⟨⟨(R u28 Z1000 28),(R Z5554 u112 112),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2001,(R Z6806 u88 88),Z2001,Z2001⟩,Z2992,Z4510⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5132 u78 78),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1286 93),(R (R Z5709 u96 96) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2305 45),Z7393,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3359⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5372 u96 96),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u29 Z1502 29),(R Z5855 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2578 49),Z7770,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z6476 u88 88),Z1837,Z1837⟩,Z2804,(R Z4187 u78 78)⟩,⟨⟨(R Z1038 u88 88),Z5586,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z2095 45),(R Z6877 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3038,Z4566⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5163 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1355 u92 92),(R Z5732 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),Z7532,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3489⟩,⟨⟨(R u65 Z441 65),Z5406,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1557 29),Z6084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),Z7825,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩,⟨⟨Z934,Z5511,Z934,Z934⟩,⟨(R u98 Z1857 98),Z6624,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u56 Z2852 56),Z4322⟩,⟨⟨Z1111,(R Z5606 u96 96),Z1111,Z1111⟩,⟨(R u98 Z2171 98),Z7039,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u124 (R Z3101 u92 92) 124),Z4671⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5318,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1408 u92 92),Z5768,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2492 49),Z7559,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3593⟩,⟨⟨(R Z509 u76 76),(R Z5432 u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u98 Z1751 98),Z6208,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 Z2714 113),Z3857⟩,⟨⟨Z979,Z5531,Z979,Z979⟩,⟨(R u98 Z1956 98),(R Z6688 u64 64),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2942,Z4443⟩,⟨⟨Z1155,Z5641,Z1155,Z1155⟩,⟨Z2210,Z7202,Z2210,Z2210⟩,Z3205,(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5115 u78 78),Z35,Z35⟩,⟨Z1206,Z5678,Z1206,Z1206⟩,⟨(R u12 Z2249 12),Z7312,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3319⟩,⟨⟨Z292,Z5354,Z292,Z292⟩,⟨(R u93 Z1485 93),(R Z5821 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),(R Z7662 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5458 u96 96),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6420,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2778,(R Z4138 u78 78)⟩,⟨⟨(R u28 Z1004 28),(R Z5560 u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2032,(R Z6820 u88 88),Z2032,Z2032⟩,Z3018,(R Z4519 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5138 u78 78) u96 96),Z88,Z88⟩,⟨(R u93 Z1299 93),(R Z5716 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2314 109),Z7494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3382⟩,⟨⟨(R u72 Z383 72),(R Z5382 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1506 29),Z5996,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2588 49),(R Z7775 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩,⟨⟨Z906,(R Z5487 u103 103),Z906,Z906⟩,⟨(R Z1844 u34 34),(R (R Z6492 u64 64) u88 88),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R Z2834 u103 103) u120 120),Z4266⟩,⟨⟨Z1042,(R Z5590 u103 103),Z1042,Z1042⟩,⟨(R u109 Z2116 109),Z6951,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3079 124),Z4586⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1359 u92 92),(R (R Z5738 u96 96) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2385 45),Z7540,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3500⟩,⟨⟨Z459,Z5417,Z459,Z459⟩,⟨(R u93 Z1590 93),Z6108,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2640 56),Z7835,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3827⟩,⟨⟨Z954,Z5515,Z954,Z954⟩,⟨Z1864,Z6640,Z1864,Z1864⟩,(R (R u56 Z2861 56) u64 64),(R Z4349 u112 112)⟩,⟨⟨Z1128,(R Z5617 u103 103),Z1128,Z1128⟩,⟨(R u98 Z2179 98),Z7086,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u45 (R u29 Z3115 29) 45),Z4731⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5325,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R Z5781 u112 112),Z1412,Z1412⟩,⟨(R u113 Z2507 113),(R Z7573 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨(R u79 Z550 79),Z5437,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u98 Z1757 98),(R Z6232 u64 64),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2734,Z3873⟩,⟨⟨Z988,(R Z5536 u96 96),Z988,Z988⟩,⟨(R u98 Z1963 98),(R Z6708 u64 64),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z2970 u60 60),(R Z4451 u112 112)⟩,⟨⟨Z1167,Z5652,Z1167,Z1167⟩,⟨Z2215,Z7209,Z2215,Z2215⟩,Z3209,(R Z5093 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5100 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1190,(R Z5657 u96 96),Z1190,Z1190⟩,⟨Z2235,(R Z7235 u88 88),Z2235,Z2235⟩,(R Z3235 u64 64)⟩,⟨⟨Z264,Z5334,Z264,Z264⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5794 u103 103),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2514 113),(R Z7622 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩,⟨⟨(R Z562 u76 76),Z5445,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,(R u56 Z2745 56),Z3878⟩,⟨⟨Z993,Z5545,Z993,Z993⟩,⟨Z1981,(R Z6763 u64 64),Z1981,Z1981⟩,(R u124 Z2984 124),Z4479⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5121 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1216 56),(R Z5686 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2270,(R Z7369 u64 64),Z2270,Z2270⟩,Z3335⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z5363 u96 96),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1492 93),(R (R Z5831 u103 103) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7667 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3716⟩,⟨⟨(R u79 Z768 79),Z5467,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1824,Z6440,Z1824,Z1824⟩,(R Z2784 u120 120),(R (R Z4147 u78 78) u96 96)⟩,⟨⟨(R u28 Z1009 28),(R Z5567 u112 112),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2041,(R Z6855 u64 64),Z2041,Z2041⟩,(R u124 Z3029 124),(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1322 28),(R Z5723 u96 96),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2320 109),(R Z7505 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩,⟨⟨(R u72 Z392 72),(R Z5391 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1531 93),Z6016,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),(R Z7795 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩,⟨⟨Z923,Z5497,Z923,Z923⟩,⟨Z1849,Z6588,Z1849,Z1849⟩,(R Z2839 u103 103),Z4286⟩,⟨⟨(R u93 Z1082 93),Z5597,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,(R Z7008 u64 64),Z2136,Z2136⟩,(R u124 Z3086 124),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5181 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1375,(R Z5752 u96 96),Z1375,Z1375⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7545 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3527⟩,⟨⟨(R u12 Z475 12),(R Z5423 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6156,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2664,Z7846,Z2664,Z2664⟩,Z3845⟩,⟨⟨Z962,Z5522,Z962,Z962⟩,⟨Z1934,Z6668,Z1934,Z1934⟩,(R u49 Z2901 49),(R Z4378 u96 96)⟩,⟨⟨(R Z1143 u88 88),(R Z5625 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2191,Z7093,Z2191,Z2191⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5077 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5104 u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u88 88),(R Z5664 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2239,(R Z7271 u64 64),Z2239,Z2239⟩,Z3260⟩,⟨⟨(R Z270 u8 8),Z5343,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),Z5805,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,(R Z7653 u88 88),Z2522,Z2522⟩,Z3649⟩,⟨⟨(R u12 Z574 12),(R Z5449 u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1787,(R Z6292 u64 64),Z1787,Z1787⟩,(R u56 Z2750 56),Z3882⟩,⟨⟨(R u28 Z997 28),(R Z5551 u103 103),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1996,Z6798,Z1996,Z1996⟩,(R u124 Z2988 124),(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5127 u78 78) u96 96),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u29 Z1266 29),(R Z5700 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7379,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3351⟩,⟨⟨(R u72 Z329 72),(R Z5367 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5845 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7681 u64 64) u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R Z6464 u88 88),Z1828,Z1828⟩,(R u56 Z2796 56),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1031,Z5575,Z1031,Z1031⟩,⟨(R u72 Z2069 72),(R Z6868 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3033 124),(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5152 u78 78) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1351,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1351,Z1351⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7510 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3456⟩,⟨⟨Z429,(R Z5398 u112 112),Z429,Z429⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨(R u113 Z2613 113),(R Z7811 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩,⟨⟨Z929,Z5508,Z929,Z929⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,(R u56 Z2846 56),Z4306⟩,⟨⟨Z1095,(R Z5601 u96 96),Z1095,Z1095⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z7021 u64 64),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,(R u124 Z3095 124),(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5192 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1403,(R (R Z5763 u103 103) u112 112),Z1403,Z1403⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7554,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3540⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5429,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2705,Z3852⟩,⟨⟨Z970,Z5526,Z970,Z970⟩,⟨(R Z1948 u46 46),Z6681,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u113 Z2927 113),(R Z4425 u96 96)⟩,⟨⟨(R Z1147 u88 88),(R Z5631 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2203,(R Z7162 u64 64),Z2203,Z2203⟩,(R (R Z3181 u46 46) u64 64),(R Z5086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5110 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1202,Z5673,Z1202,Z1202⟩,⟨Z2243,Z7307,Z2243,Z2243⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z285 72),Z5351,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1477 29),Z5816,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2527 49),(R (R Z7659 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5455 u96 96),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1799,(R Z6400 u64 64),Z1799,Z1799⟩,Z2769,Z3886⟩,⟨⟨Z1001,Z5557,Z1001,Z1001⟩,⟨Z2002,Z6811,Z2002,Z2002⟩,Z2999,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5133 u78 78) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R Z5710 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),(R Z7489 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩,⟨⟨(R u79 Z340 79),(R Z5374 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1503 29),Z5862,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2579 49),Z7771,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩,⟨⟨Z883,(R Z5482 u103 103),Z883,Z883⟩,⟨Z1838,(R Z6480 u88 88),Z1838,Z1838⟩,Z2807,Z4254⟩,⟨⟨(R Z1039 u92 92),(R Z5587 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2107,(R Z6880 u64 64),Z2107,Z2107⟩,Z3043,(R Z4570 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5164 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1356 u92 92),(R (R Z5733 u96 96) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2382,Z7533,Z2382,Z2382⟩,Z3491⟩,⟨⟨(R u65 Z446 65),Z5407,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1564 29),Z6088,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2617 113),(R Z7826 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3806⟩,⟨⟨Z936,Z5512,Z936,Z936⟩,⟨(R u98 Z1858 98),(R Z6628 u64 64),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u56 Z2853 56),(R Z4325 u96 96)⟩,⟨⟨Z1114,(R Z5607 u96 96),Z1114,Z1114⟩,⟨(R u98 Z2176 98),Z7054,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u124 (R Z3102 u92 92) 124),(R Z4675 u112 112)⟩⟩,⟨⟨⟨Z194,Z5320,Z194,Z194⟩,⟨(R Z1409 u92 92),Z5773,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2496 49),(R Z7570 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3596⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5434,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u98 Z1753 98),Z6212,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨Z980,(R Z5533 u96 96),Z980,Z980⟩,⟨(R u98 Z1957 98),Z6692,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2946,Z4445⟩,⟨⟨Z1158,Z5642,Z1158,Z1158⟩,⟨Z2211,(R Z7203 u88 88),Z2211,Z2211⟩,Z3206,(R Z5090 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5116 u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1208 56),Z5679,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u12 Z2251 12),Z7313,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3320⟩,⟨⟨Z300,Z5357,Z300,Z300⟩,⟨(R u93 Z1486 93),(R Z5822 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),(R Z7663 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3697⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5459 u96 96) u112 112),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1815 u97 97),Z6424,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2780,(R Z4139 u78 78)⟩,⟨⟨Z1005,(R (R Z5561 u103 103) u112 112),Z1005,Z1005⟩,⟨(R u56 Z2033 56),(R Z6821 u88 88),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R Z3021 u60 60),(R (R Z4522 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5139 u78 78) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1304,(R (R Z5717 u96 96) u103 103),Z1304,Z1304⟩,⟨(R u109 Z2315 109),Z7495,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3384⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5385 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1507 29),Z6000,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2589 49),(R Z7781 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3760⟩,⟨⟨Z907,Z5488,Z907,Z907⟩,⟨(R u98 Z1845 98),Z6572,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2835 u120 120),(R Z4270 u96 96)⟩,⟨⟨(R u29 Z1044 29),Z5591,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z6952,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3080 124),Z4599⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5170 u78 78) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R Z5741 u96 96),Z1360,Z1360⟩,⟨(R u45 Z2393 45),Z7541,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3501⟩,⟨⟨(R u12 Z460 12),Z5418,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6120,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u56 Z2647 56),(R Z7836 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3829⟩,⟨⟨Z957,(R Z5516 u112 112),Z957,Z957⟩,⟨(R u45 Z1873 45),Z6648,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R u56 Z2862 56) u64 64),(R Z4351 u112 112)⟩,⟨⟨Z1139,Z5619,Z1139,Z1139⟩,⟨(R u98 Z2180 98),Z7087,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u45 (R u29 Z3121 29) 45),(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5327,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u28 Z1414 28),(R Z5782 u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2508 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩,⟨⟨(R u79 Z551 79),(R Z5438 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6244,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u56 Z2736 56),Z3874⟩,⟨⟨Z989,(R (R Z5537 u96 96) u112 112),Z989,Z989⟩,⟨(R u98 Z1967 98),(R Z6712 u64 64),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u124 Z2973 124),Z4462⟩,⟨⟨Z1169,(R Z5653 u96 96),Z1169,Z1169⟩,⟨Z2223,(R Z7229 u88 88),Z2223,Z2223⟩,Z3211,(R (R Z5094 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5101 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R (R Z5658 u96 96) u112 112),Z1193,Z1193⟩,⟨Z2236,(R (R Z7237 u64 64) u88 88),Z2236,Z2236⟩,Z3237⟩,⟨⟨Z265,(R Z5335 u112 112),Z265,Z265⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5795 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2515 113),Z7625,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩,⟨⟨(R u12 Z567 12),(R Z5446 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1770,Z6280,Z1770,Z1770⟩,(R u56 Z2747 56),Z3879⟩,⟨⟨(R u28 Z994 28),(R Z5546 u112 112),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1983,Z6771,Z1983,Z1983⟩,(R u124 Z2985 124),(R Z4483 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5122 u78 78) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u56 Z1219 56),Z5692,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u124 Z2271 124),Z7370,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3337⟩,⟨⟨(R Z323 u8 8),(R Z5364 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),(R Z5837 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3719⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5468 u112 112),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1825,Z6444,Z1825,Z1825⟩,(R Z2786 u120 120),(R (R Z4159 u78 78) u103 103)⟩,⟨⟨Z1018,Z5570,Z1018,Z1018⟩,⟨(R u56 Z2042 56),Z6859,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3030 124),(R (R Z4535 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5146 u78 78) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z1323 28),(R Z5724 u96 96),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2322 109),(R Z7506 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5392 u103 103) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1533 93),(R Z6028 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2604 113),(R Z7802 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩,⟨⟨Z924,Z5498,Z924,Z924⟩,⟨Z1851,Z6592,Z1851,Z1851⟩,(R u56 Z2841 56),Z4290⟩,⟨⟨(R u93 Z1083 93),(R Z5598 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2152,Z7009,Z2152,Z2152⟩,(R u124 Z3089 124),(R (R Z4630 u103 103) u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5182 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1380,(R Z5753 u103 103),Z1380,Z1380⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7546,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3528⟩,⟨⟨Z478,Z5424,Z478,Z478⟩,⟨(R (R Z1630 u16 16) u64 64),Z6164,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u124 Z2669 124),(R Z7848 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3847⟩,⟨⟨Z967,Z5523,Z967,Z967⟩,⟨Z1940,(R Z6672 u64 64),Z1940,Z1940⟩,(R u49 Z2902 49),(R Z4403 u112 112)⟩,⟨⟨(R Z1144 u88 88),(R Z5626 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2197,(R Z7094 u64 64),Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5080 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5106 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),(R Z5667 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2240,Z7274,Z2240,Z2240⟩,Z3261⟩,⟨⟨(R u72 Z276 72),(R Z5344 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1474 29),Z5806,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2523 49),(R Z7654 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5452,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1788,(R Z6356 u88 88),Z1788,Z1788⟩,Z2751,Z3883⟩,⟨⟨(R u28 Z998 28),Z5552,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1998,Z6799,Z1998,Z1998⟩,Z2989,Z4506⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5129 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1267 29),(R Z5701 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2302 45),(R Z7382 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3352⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z5368 u96 96) u112 112),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1500,(R Z5846 u112 112),Z1500,Z1500⟩,⟨Z2575,(R Z7682 u88 88),Z2575,Z2575⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,(R Z6468 u88 88),Z1835,Z1835⟩,(R u56 Z2797 56),(R Z4182 u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5579 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6873 u64 64),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,(R u124 Z3034 124),(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5157 u78 78) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R (R Z5730 u96 96) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2360 109),(R (R Z7511 u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3458⟩,⟨⟨(R u65 Z434 65),Z5401,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1554 29),(R Z6056 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2614 113),(R Z7814 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩,⟨⟨Z932,Z5509,Z932,Z932⟩,⟨(R u98 Z1855 98),Z6616,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u56 Z2847 56),Z4313⟩,⟨⟨Z1107,(R Z5602 u96 96),Z1107,Z1107⟩,⟨(R u98 Z2164 98),(R Z7026 u64 64),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u124 Z3099 124),Z4651⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5314,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1406,(R Z5766 u103 103),Z1406,Z1406⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7555,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3542⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5430,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u98 Z1749 98),Z6200,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨Z971,(R Z5527 u112 112),Z971,Z971⟩,⟨(R (R Z1949 u34 34) u46 46),Z6683,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,(R u113 Z2933 113),(R Z4426 u96 96)⟩,⟨⟨Z1148,Z5632,Z1148,Z1148⟩,⟨Z2204,Z7165,Z2204,Z2204⟩,(R (R Z3182 u46 46) u64 64),(R Z5087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5113 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,Z5674,Z1203,Z1203⟩,⟨(R u12 Z2246 12),(R Z7308 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3317⟩,⟨⟨(R u72 Z286 72),(R Z5352 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1483 29),(R Z5817 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2529 49),(R Z7660 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5456 u96 96) u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6404 u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2770,(R Z4126 u78 78)⟩,⟨⟨Z1002,Z5558,Z1002,Z1002⟩,⟨Z2003,Z6812,Z2003,Z2003⟩,Z3011,(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5136 u78 78),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1292 93),(R Z5711 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u45 Z2312 45) u46 46),Z7492,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3373⟩,⟨⟨(R u79 Z343 79),Z5376,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1504 29),(R Z5868 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2586 49),Z7773,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3756⟩,⟨⟨Z894,(R (R Z5483 u103 103) u112 112),Z894,Z894⟩,⟨(R Z1840 u34 34),(R Z6484 u88 88),(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2828,Z4258⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5588,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),(R Z6947 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3044,(R Z4571 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5165 u78 78) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1357 u92 92),(R Z5736 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2383 45),(R Z7538 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩,⟨⟨(R u65 Z447 65),(R Z5410 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1566 29),Z6096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2628,(R Z7831 u64 64),Z2628,Z2628⟩,Z3823⟩,⟨⟨Z941,(R Z5513 u103 103),Z941,Z941⟩,⟨(R u98 Z1859 98),Z6632,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u56 Z2856 56),(R Z4326 u96 96)⟩,⟨⟨Z1117,(R Z5609 u103 103),Z1117,Z1117⟩,⟨(R u98 Z2177 98),Z7082,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u124 (R Z3103 u92 92) 124),(R Z4703 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5321,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1410 u92 92),Z5777,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2505 49),(R Z7571 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩,⟨⟨Z512,(R Z5435 u103 103),Z512,Z512⟩,⟨(R u98 Z1755 98),Z6224,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u113 Z2720 113),Z3866⟩,⟨⟨Z985,(R (R Z5534 u96 96) u103 103),Z985,Z985⟩,⟨(R u98 Z1961 98),Z6696,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2953,Z4446⟩,⟨⟨Z1160,(R Z5645 u112 112),Z1160,Z1160⟩,⟨Z2212,Z7206,Z2212,Z2212⟩,Z3207,(R (R Z5091 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5118 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 Z1210 56),(R Z5681 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2253,Z7314,Z2253,Z2253⟩,Z3325⟩,⟨⟨Z316,(R Z5358 u112 112),Z316,Z316⟩,⟨(R u93 Z1488 93),(R Z5826 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7664 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3704⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5462 u96 96),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6428,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2781 u120 120),(R Z4142 u78 78)⟩,⟨⟨(R u28 Z1006 28),(R Z5564 u103 103),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2035,(R Z6822 u88 88),Z2035,Z2035⟩,(R Z3023 u60 60),(R (R Z4523 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5140 u78 78) u96 96) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5718 u96 96),Z1307,Z1307⟩,⟨(R u109 Z2316 109),(R Z7500 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3385⟩,⟨⟨(R u72 Z386 72),Z5388,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1508 29),Z6004,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2590 49),(R Z7786 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3761⟩,⟨⟨Z920,(R Z5489 u112 112),Z920,Z920⟩,⟨(R u98 Z1846 98),Z6576,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z2836 u103 103) u120 120),Z4274⟩,⟨⟨(R u93 Z1070 93),Z5592,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z6953,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3081 124),(R Z4603 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5171 u78 78) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1368 28),(R Z5742 u96 96),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2394 45),Z7542,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3503⟩,⟨⟨(R u12 Z470 12),Z5419,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1592 93),(R Z6124 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2652 u60 60),(R Z7839 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3830⟩,⟨⟨Z958,Z5519,Z958,Z958⟩,⟨(R u109 Z1905 109),(R Z6652 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u56 Z2864 56) u64 64),Z4366⟩,⟨⟨Z1140,(R Z5620 u112 112),Z1140,Z1140⟩,⟨(R u98 Z2182 98),Z7088,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u45 (R u29 Z3124 29) 45),(R Z5074 u78 78)⟩⟩,⟨⟨⟨Z247,Z5328,Z247,Z247⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5789 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2510 113),(R Z7604 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),Z5441,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6260,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u56 Z2738 56),Z3875⟩,⟨⟨Z990,(R Z5540 u96 96),Z990,Z990⟩,⟨(R u98 Z1968 98),(R Z6752 u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u124 Z2975 124),Z4466⟩,⟨⟨Z1170,(R Z5654 u96 96),Z1170,Z1170⟩,⟨Z2224,(R Z7230 u88 88),Z2224,Z2224⟩,(R Z3232 u64 64),(R Z5095 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5102 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u88 88),(R Z5661 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2237,Z7257,Z2237,Z2237⟩,Z3242⟩,⟨⟨Z267,Z5338,Z267,Z267⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5800,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2517 113),(R Z7629 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3645⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5447,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1782,Z6284,Z1782,Z1782⟩,(R u56 Z2748 56),Z3880⟩,⟨⟨Z995,Z5549,Z995,Z995⟩,⟨Z1984,(R Z6778 u64 64),Z1984,Z1984⟩,(R u124 Z2986 124),Z4487⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5125 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5696,Z1254,Z1254⟩,⟨(R u124 Z2276 124),Z7373,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3339⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R (R Z5365 u96 96) u103 103),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1495 93),Z5841,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7677 u64 64) u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,(R Z6448 u64 64),Z1826,Z1826⟩,Z2787,(R Z4166 u78 78)⟩,⟨⟨Z1019,Z5571,Z1019,Z1019⟩,⟨(R u56 Z2044 56),(R Z6862 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3031 124),(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5147 u78 78) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,(R (R Z5725 u96 96) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2323 109),(R Z7508 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3454⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5395 u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2605 113),(R Z7807 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3771⟩,⟨⟨Z926,(R Z5501 u112 112),Z926,Z926⟩,⟨Z1852,(R Z6600 u64 64),Z1852,Z1852⟩,(R u56 Z2843 56),(R Z4294 u112 112)⟩,⟨⟨(R u93 Z1088 93),(R Z5599 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2158 u34 34) u46 46),Z7011,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,(R u124 Z3090 124),(R (R Z4631 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5185 u78 78) u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1400,(R Z5761 u103 103),Z1400,Z1400⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7551 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z495,Z5425,Z495,Z495⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6168 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2674 124),(R Z7851 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3849⟩,⟨⟨Z968,(R Z5524 u103 103),Z968,Z968⟩,⟨(R (R Z1945 u34 34) u46 46),Z6676,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,(R u49 Z2907 49),Z4413⟩,⟨⟨(R Z1145 u88 88),(R (R Z5627 u103 103) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2198,(R Z7144 u64 64),Z2198,Z2198⟩,(R u109 (R u93 Z3151 93) 109),(R Z5082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5107 u78 78) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),Z5671,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,(R Z7277 u64 64),Z2241,Z2241⟩,Z3263⟩,⟨⟨(R u72 Z277 72),(R Z5347 u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1475 29),(R Z5809 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2524 49),(R Z7657 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5453,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1789,Z6372,Z1789,Z1789⟩,Z2754,Z3884⟩,⟨⟨Z999,Z5553,Z999,Z999⟩,⟨Z1999,(R Z6805 u64 64),Z1999,Z1999⟩,Z2991,Z4507⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5130 u78 78) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),Z5707,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),Z7390,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩,⟨⟨(R u72 Z332 72),(R Z5371 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1501 29),Z5852,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2577 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5480,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,(R Z6472 u88 88),Z1836,Z1836⟩,Z2801,(R Z4186 u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5580 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z2084 45),Z6876,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3035 124),(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5160 u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1354 u92 92),(R (R Z5731 u96 96) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2361 109),Z7531,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3488⟩,⟨⟨(R u65 Z440 65),(R Z5403 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1555 29),Z6080,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2615 113),(R Z7816 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799⟩,⟨⟨Z933,(R Z5510 u96 96),Z933,Z933⟩,⟨(R u98 Z1856 98),Z6620,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u56 Z2850 56),Z4314⟩,⟨⟨Z1108,(R (R Z5603 u96 96) u112 112),Z1108,Z1108⟩,⟨(R u98 Z2170 98),Z7029,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u124 (R Z3100 u92 92) 124),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5316 u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1407 u92 92),(R Z5767 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7556 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5431,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u98 Z1750 98),Z6204,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2713 113),Z3855⟩,⟨⟨Z972,Z5530,Z972,Z972⟩,⟨(R u98 Z1951 98),Z6684,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2934 113),(R Z4438 u103 103)⟩,⟨⟨Z1154,(R Z5638 u112 112),Z1154,Z1154⟩,⟨Z2209,Z7180,Z2209,Z2209⟩,Z3195,(R Z5088 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5114 u78 78),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u56 Z1205 56),(R Z5675 u112 112),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2247,Z7311,Z2247,Z2247⟩,Z3318⟩,⟨⟨(R u72 Z289 72),Z5353,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1484 93),(R (R Z5818 u103 103) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2531 49),(R Z7661 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5457 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6416,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2777,(R Z4134 u78 78)⟩,⟨⟨(R u28 Z1003 28),(R Z5559 u103 103),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2030,(R Z6817 u64 64),Z2030,Z2030⟩,Z3016,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5137 u78 78),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1293 93),(R (R Z5712 u96 96) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),Z7493,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5377 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5984 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),Z7774,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3758⟩,⟨⟨Z905,(R Z5486 u103 103),Z905,Z905⟩,⟨Z1843,(R Z6488 u88 88),Z1843,Z1843⟩,Z2831,Z4262⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5589,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),Z6950,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3051,Z4582⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5166 u78 78) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,(R Z5737 u96 96),Z1358,Z1358⟩,⟨(R u45 Z2384 45),Z7539,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3498⟩,⟨⟨(R Z455 u77 77),(R Z5411 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1568 29),(R Z6100 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u56 Z2634 56),(R Z7832 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3826⟩,⟨⟨Z953,Z5514,Z953,Z953⟩,⟨(R u98 Z1860 98),Z6636,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u56 Z2859 56),Z4330⟩,⟨⟨Z1119,(R Z5612 u112 112),Z1119,Z1119⟩,⟨Z2178,(R Z7083 u88 88),Z2178,Z2178⟩,(R u124 (R Z3104 u92 92) 124),(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5322 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1411 u92 92),Z5778,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2506 113),(R Z7572 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨(R u12 Z522 12),Z5436,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u98 Z1756 98),Z6228,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2731,Z3868⟩,⟨⟨Z986,(R Z5535 u96 96),Z986,Z986⟩,⟨(R u98 Z1962 98),(R Z6700 u64 64),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2965,(R Z4450 u112 112)⟩,⟨⟨Z1165,(R Z5646 u112 112),Z1165,Z1165⟩,⟨Z2214,Z7207,Z2214,Z2214⟩,Z3208,(R Z5092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5119 u78 78) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1212,(R (R Z5682 u103 103) u112 112),Z1212,Z1212⟩,⟨(R u12 Z2255 12),(R Z7319 u64 64),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3331⟩,⟨⟨Z319,Z5361,Z319,Z319⟩,⟨(R u93 Z1489 93),(R Z5827 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),(R Z7665 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5463 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1818,Z6432,Z1818,Z1818⟩,(R Z2782 u120 120),(R Z4143 u78 78)⟩,⟨⟨(R u28 Z1007 28),(R Z5565 u103 103),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u56 Z2036 56),(R Z6823 u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u124 Z3026 124),(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5141 u78 78) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1311 28),(R Z5719 u96 96),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2318 109),(R Z7503 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3405⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5389,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1509 29),Z6008,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2591 49),Z7789,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3762⟩,⟨⟨Z921,Z5493,Z921,Z921⟩,⟨(R u98 Z1847 98),Z6580,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R (R Z2837 u103 103) u120 120),Z4278⟩,⟨⟨(R u93 Z1076 93),(R Z5593 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),(R Z6958 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3083 124),Z4619⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5176 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1369 28),(R (R Z5745 u96 96) u112 112),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2396 45),Z7543,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3505⟩,⟨⟨(R u12 Z471 12),(R Z5420 u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6136,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u124 Z2662 124),Z7844,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3842⟩,⟨⟨Z959,Z5520,Z959,Z959⟩,⟨(R u109 Z1906 109),Z6656,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u56 Z2865 56) u64 64),Z4367⟩,⟨⟨Z1141,Z5623,Z1141,Z1141⟩,⟨Z2185,Z7089,Z2185,Z2185⟩,(R u45 (R u29 Z3125 29) 45),(R Z5075 u78 78)⟩⟩,⟨⟨⟨Z255,(R Z5329 u96 96),Z255,Z255⟩,⟨(R u28 Z1418 28),(R Z5790 u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2511 113),(R Z7611 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),Z5442,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6264,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2742,Z3876⟩,⟨⟨(R u28 Z991 28),(R Z5541 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u98 Z1969 98),Z6756,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u124 Z2976 124),(R Z4470 u96 96)⟩,⟨⟨Z1172,(R (R Z5655 u96 96) u103 103),Z1172,Z1172⟩,⟨Z2225,(R Z7231 u88 88),Z2225,Z2225⟩,(R Z3233 u64 64),(R Z5096 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23115 ok23115)
