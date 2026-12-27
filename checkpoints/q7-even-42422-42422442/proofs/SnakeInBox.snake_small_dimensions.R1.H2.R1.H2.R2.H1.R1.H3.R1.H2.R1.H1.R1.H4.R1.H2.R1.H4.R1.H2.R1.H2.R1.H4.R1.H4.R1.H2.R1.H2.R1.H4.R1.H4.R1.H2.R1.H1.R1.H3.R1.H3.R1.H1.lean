import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 792708304966385672) (lf 57349)) (node (lf 12148121765) (lf 864786796906020910) (lf 90166933520420) (lf 12148121765)) (node (lf 565315) (lf 7084360459103108497438) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 137997836943368) (lf 14832738461) (lf 14832738461))) (node (node (lf 1122313) (lf 3359035) (lf 882782499758440460) (lf 1122313)) (node (lf 130304812884133) (lf 1008922871206674499) (lf 108858631045176) (lf 130304812884133)) (node (lf 114912455614661) (lf 9150449846254446313516) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1130538755930636302) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3309933) (lf 8781532962685419290638) (lf 9346855575561)) (node (lf 16308936883) (lf 1135002771930857488) (lf 1108019656671527016) (lf 16308936883)) (node (lf 1071978771065159878) (lf 7379517383576880857140) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15973843152) (lf 882796796832153638) (lf 15973843152) (lf 15973843152))) (node (node (lf 100615985488019) (lf 138551552344080) (lf 7305703369191469744150) (lf 100615985488019)) (node (lf 516147) (lf 8264916049926136627228) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 9298113881832055013440) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147497) (lf 1107993270875504708) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1204363) (lf 3293463) (lf 74773770731528) (lf 1204363)) (node (lf 15503581351) (lf 954862082686738484) (lf 7674737338654227218470) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 7822284265248361283614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 792718755963994124) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1006739467) (lf 3162439) (lf 7674512145478718750734) (lf 1006739467)) (node (lf 34637770711055) (lf 1135030259721961539) (lf 7674737355146901635140) (lf 34637770711055)) (node (lf 1925323) (lf 8265105209906579554348) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 137998642249748) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3391869) (lf 1107963581578412046) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1116992771199516688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 8265060178308352278580) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867093) (lf 1107976778201088038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 900809546141335580) (lf 936831192845123606) (lf 1269907)) (node (lf 2056363) (lf 7084369465202851627036) (lf 2056363) (lf 2056363)) (node (lf 66526963769429) (lf 9150548940839411433544) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712122612) (lf 114359611883600) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 6125057699778824273932) (lf 10000343173)) (node (lf 11812520072) (lf 954870336271843392) (lf 9076861025044543668262) (lf 11812520072)) (node (lf 12027736542807803314182) (lf 9298113863140357341214) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892581) (lf 1062934733606715404) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3539285) (lf 7231862345302922264590) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 1134992876326060048) (lf 9076861041537218084932) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 7379517380278345973806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 936833944711200790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312403) (lf 107213926793232) (lf 9002803822876323872788) (lf 10537312403)) (node (lf 65424767508519) (lf 963882476215304208) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 9150449851752004452406) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 1071953478740197424) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 34636696838159) (lf 774708756708950046) (lf 792723698129174564) (lf 34636696838159)) (node (lf 12953559197) (lf 9298059818845317169180) (lf 12953559197) (lf 12953559197)) (node (lf 1810635) (lf 9298122900026426048596) (lf 1810635) (lf 1810635)) (node (lf 909407) (lf 135250333057112) (lf 909407) (lf 909407)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 7674638245168773726220) (lf 2617368583)) (node (lf 59926672416805) (lf 963880277192015907) (lf 8707800048277673082928) (lf 59926672416805)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 85221681070094) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3375457) (lf 9076545759876487626766) (lf 17043571204103)) (node (lf 12953460911) (lf 900814488306286608) (lf 1098992666073038928) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 8265042160611307880494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 882795697320525860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 112155286855696) (lf 8781587009179482718228) (lf 1237015)) (node (lf 855784546461073558) (lf 6715326497336932417564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 990909030104334484) (lf 9298167919530025418806) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 138005219033144) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1843357) (lf 878301994438541356) (lf 7305793448880598712356) (lf 1843357)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 738675560167014408) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 5239505895649074839560) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 792708308187611144) (lf 286727)) (node (lf 15369412773) (lf 918829992434565166) (lf 9076861023945032040484) (lf 15369412773)) (node (lf 1614019) (lf 7896017198347805163550) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 936825694213242892) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 1135023665269669972) (lf 114356189265976) (lf 8707655931444491223180)) (node (lf 114362699792580) (lf 8265042159511796252716) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047274535) (lf 792718756500865044) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3342703) (lf 891790798524825614) (lf 44531361898505)) (node (lf 1482805) (lf 918833285130780688) (lf 1482805) (lf 1482805)) (node (lf 1071978771065127054) (lf 7527136372163099492404) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15973613744) (lf 936839992360697894) (lf 15973613744) (lf 15973613744))) (node (node (lf 118209782210711) (lf 774704902311346204) (lf 7305793441184017317910) (lf 118209782210711)) (node (lf 1548467) (lf 7084333436405832597532) (lf 1548467) (lf 1548467)) (node (lf 999917328870719638) (lf 9150593972437638709312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440295481) (lf 108862053744710) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1089541) (lf 3440925) (lf 6493893502061884063756) (lf 1089541)) (node (lf 100617059360903) (lf 1008905279020490804) (lf 9002902911963730853926) (lf 100617059360903)) (node (lf 125908377215173) (lf 9298023791147809767454) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510288977) (lf 882790748511567884) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3293511) (lf 6493929531958414721038) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 711654505045000208) (lf 936856480538820676) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 9298167914032467279916) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196222757368004680) (lf 1130534358286712852) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013723795) (lf 3539325) (lf 9076473705580984451092) (lf 12013723795)) (node (lf 134702322458773) (lf 954868679756480528) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 9150539922645040398388) (lf 15101206733) (lf 15101206733)) (node (lf 112434528969722038816768052) (lf 882802294390292528) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164980977407000588) (lf 918820090991370268) (lf 82470352125974) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 8264961085922410414108) (lf 4362575925) (lf 4362575925)) (node (lf 12691900407449987498068) (lf 9298276015816687157320) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2072827) (lf 1062963871671484496) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 7305649320498383061004) (lf 11074117765)) (node (lf 11745468587) (lf 1008911876090257472) (lf 1107982273275691056) (lf 11745468587)) (node (lf 13490512007) (lf 9150593953745941037086) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 1130538755796418572) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3178841) (lf 738668411193950222) (lf 112710479093893)) (node (lf 1450033) (lf 819741997224149008) (lf 9076734941847163109446) (lf 1450033)) (node (lf 130306155323589) (lf 9150404811357684154414) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 137998776467478) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670547) (lf 98960543219728) (lf 7305793440084505690132) (lf 117108525670547)) (node (lf 65424633159703) (lf 963886874261880848) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 1130538758212337712) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399830) (lf 900806791725080606) (lf 792723700276658212) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 9150503880653881835548) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 9150593984532266614870) (lf 1827019) (lf 1827019)) (node (lf 1024097) (lf 130852286480488) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 9002803818478277361676) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 1008916280780783688) (lf 1071953475720118320) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 9150395803058917769260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 891797947900542990) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750407) (lf 3539297) (lf 7674638246268285353998) (lf 25840603750407)) (node (lf 1450157) (lf 1008900880973791248) (lf 1098992666073170000) (lf 1450157)) (node (lf 14966988999) (lf 8265060175009817395246) (lf 14966988999) (lf 14966988999)) (node (lf 1648378493627318318) (lf 1130517866685792292) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10256632915856606773254) (lf 117653515821072) (lf 6125057705276382412822) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 7822131141761518780444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269653250196) (lf 7896107289032050409536) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775308983) (lf 1130517868833275972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 900814494413422636) (lf 7674737337554715590692) (lf 319523)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 1130500272620437512) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 5460875831733246869512) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 882780299661443080) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1008901980485607470) (lf 891803990382542886) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7379517371482252951582) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 698136016963354636) (lf 6376054815) (lf 6376054815))) (node (node (lf 1188989885118226436) (lf 3506497) (lf 1107962482066653196) (lf 1188989885118226436)) (node (lf 1433647) (lf 1117010368419266646) (lf 1107999865461932088) (lf 1433647)) (node (lf 114362699792520) (lf 7896125292435443646508) (lf 114362699792520) (lf 114362699792520)) (node (lf 7986798663) (lf 1130511268542185492) (lf 7986798663) (lf 7986798663))) (node (node (lf 44533509398541) (lf 3162487) (lf 936826793724870670) (lf 44533509398541)) (node (lf 64324987412517) (lf 1116991671687872528) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 9150449850652492824628) (lf 44535388905489) (lf 44535388905489)) (node (lf 13651122103080490516530) (lf 91269867831334) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1237129) (lf 878297595318222876) (lf 9076680872263355498518) (lf 1237129)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 7896125307828606435400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 1062958374113345606) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 6051198665889813790732) (lf 4630585349)) (node (lf 11879637157) (lf 1008906378532118582) (lf 8707800042780114944038) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 9150485867354883948574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095056) (lf 936825693675937804) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155085) (lf 3391821) (lf 675618015336906766) (lf 1155085)) (node (lf 131403519221927) (lf 819740897712504848) (lf 9076734940747651481668) (lf 131403519221927)) (node (lf 59928820162629) (lf 7379508373079091216430) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 747682760361295894) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 3473791) (lf 7674584206371291693076) (lf 29139004465171)) (node (lf 1098977826827436180) (lf 1135012667535654928) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916691) (lf 9150593965840568942644) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 936845489918836784) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312397) (lf 963877533110681628) (lf 6494001601647080685604) (lf 10537312397)) (node (lf 4094074925) (lf 7822284264148849655836) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 9298113888429124780108) (lf 778333) (lf 778333)) (node (lf 14020088509751603462204) (lf 10402725976) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 9076536751577721241612) (lf 13221798021)) (node (lf 15772016811) (lf 1116999922857476160) (lf 882802290967740464) (lf 15772016811)) (node (lf 15503777927) (lf 7084333445201925619756) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1130485979371716622) (lf 1892515) (lf 1892515))) (node (node (lf 918820095354028164) (lf 3342681) (lf 747675607227482126) (lf 918820095354028164)) (node (lf 35737416605713) (lf 954849988058529808) (lf 1062958370959196230) (lf 35737416605713)) (node (lf 130306155323533) (lf 7822284274044454305838) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 1130534358420930582) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147925125) (lf 105564055535632) (lf 9002893894868871446548) (lf 12147925125)) (node (lf 93696104730989123407757334) (lf 1008923970718318608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 7896125297933001785398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040562678857908) (lf 138002668585016) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095695) (lf 1008893184392585246) (lf 9002803831672416895012) (lf 12819095695)) (node (lf 1564735) (lf 9150539909450900865052) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 698134917183275016) (lf 2056403) (lf 2056403)) (node (lf 794689) (lf 138005219033192) (lf 794689) (lf 794689)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 936825693676175372) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 963882483530252364) (lf 936856480001851448) (lf 90673421238059478307602444)) (node (lf 57730333745221) (lf 8264961094718503436332) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 85221681332238) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3342691) (lf 9076590795872761413646) (lf 96217938911371)) (node (lf 3691421747) (lf 819750793317302288) (lf 129749620686936) (lf 3691421747)) (node (lf 14966988943) (lf 9150539919346505515054) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 1062939682415673380) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 123151745310736) (lf 7305649325995941199894) (lf 12282159251)) (node (lf 66524816023607) (lf 9297870667660967264284) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426915254295) (lf 7822338327135587500096) (lf 65426915254295) (lf 65426915254295)) (node (lf 1117028513516011702) (lf 107762542248004) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1368227) (lf 918841537910636588) (lf 8781541981979301953572) (lf 1368227)) (node (lf 12819226783) (lf 9297933719155262193694) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 1130511267736879112) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 639585919782993928) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 891787499989942280) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1135014320159031342) (lf 7674728331454972461094) (lf 10847144907794593103878)) (node (lf 46734412128261) (lf 9150404802561591132190) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827031) (lf 738675560435449868) (lf 1827031) (lf 1827031))) (node (node (lf 13490004101) (lf 3227973) (lf 6124985643284297842702) (lf 13490004101)) (node (lf 61026184060943) (lf 1117015860944044099) (lf 134148204068920) (lf 61026184060943)) (node (lf 5167996939) (lf 7896161321232462676012) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 1130517865612050452) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 3449251) (lf 9076734911060837531662) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 918834384642424848) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513254010118275088) (lf 9150485879449511854132) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577880275) (lf 1071947981182058534) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 878301993364799516) (lf 8707754997987748134934) (lf 237595)) (node (lf 1466539) (lf 7527082315773431414812) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 7896161336625625464904) (lf 53332287348809) (lf 53332287348809)) (node (lf 8120901689) (lf 1098987171132375110) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 6051207673089068548108) (lf 2483200005)) (node (lf 96768164659336) (lf 918839888039215168) (lf 91266445148198) (lf 96768164659336)) (node (lf 8412670172895966150788) (lf 9298077834343338311710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 85221547114508) (lf 876647) (lf 876647))) (node (node (lf 42333143965709) (lf 3244369) (lf 9076473702282449567758) (lf 42333143965709)) (node (lf 105015105872015) (lf 954848888546885648) (lf 1098986069003272260) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 8264952088618760306734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 137998776074262) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 85766403489808) (lf 7674593213570546450452) (lf 46732801187861)) (node (lf 31339772796951) (lf 1008916274136809488) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 96767425970224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386137229) (lf 1116999920441557020) (lf 7674593222366639472676) (lf 103914386137229)) (node (lf 8389107757) (lf 9298023790048298139676) (lf 8389107757) (lf 8389107757)) (node (lf 614427) (lf 9150593979034708475980) (lf 614427) (lf 614427)) (node (lf 1139548161054572732) (lf 130852286480472) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 747674510937079820) (lf 1543577607)) (node (lf 24741897609229) (lf 918844280247222307) (lf 8781541988576371720240) (lf 24741897609229)) (node (lf 48933166964805) (lf 9150368781461153497132) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 1130494775464869902) (lf 1990851) (lf 1990851))) (node (node (lf 918828892453707908) (lf 3473755) (lf 747675609374965774) (lf 918828892453707908)) (node (lf 1369129474381414416) (lf 1134993975837704208) (lf 9076861042636729712710) (lf 1369129474381414416)) (node (lf 8707854109071898132676) (lf 9298023799943902789678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 747687708499165220) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 109962102112272) (lf 8781541973183208931348) (lf 117108525670533)) (node (lf 135801968418967) (lf 1135030259721961488) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 8265096208204882935862) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 129752774836280) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100797085) (lf 1135014319085289502) (lf 936838887815708708) (lf 15100797085)) (node (lf 532543) (lf 9298122869240100470812) (lf 532543) (lf 532543)) (node (lf 9224371956932425629850) (lf 698139315229851656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8120967233) (lf 1108015261108060268) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 1107962482066391052) (lf 11208417415)) (node (lf 97318390243469) (lf 1117004870861127756) (lf 1098986069003108408) (lf 97318390243469)) (node (lf 48933703852041) (lf 7527136367765052981292) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 1062934733740933134) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3260777) (lf 7305793436785970806798) (lf 10671480967)) (node (lf 7717969971) (lf 954858784151683088) (lf 1099008059235991640) (lf 7717969971)) (node (lf 16040845511) (lf 9298122879135705120814) (lf 16040845511) (lf 16040845511)) (node (lf 16040960209) (lf 1107975678689460260) (lf 16040960209) (lf 16040960209))) (node (node (lf 14429708439) (lf 136347495456784) (lf 8707601875600417259542) (lf 14429708439)) (node (lf 1405189058732695606) (lf 7379472334386467536924) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038939215151126) (lf 9298077853035035983936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147509) (lf 1071964473856475204) (lf 8121147509) (lf 8121147509))) (node (node (lf 29140078338053) (lf 1008913530458210348) (lf 8707800041680603316260) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 7895990176750040891422) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 1130517864806744072) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 6124994647185017716744) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 7231916385199915925512) (lf 90117)) (node (lf 11611185285) (lf 864786790463569966) (lf 1062939679261392932) (lf 11611185285)) (node (lf 581699) (lf 7379508364282998194206) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 1062934733338279944) (lf 16980353181) (lf 16980353181))) (node (node (lf 40133315338247) (lf 3391803) (lf 7674737324360576057356) (lf 40133315338247)) (node (lf 130303739076749) (lf 1008922877850550356) (lf 1071965570347876408) (lf 130303739076749)) (node (lf 110514274869385) (lf 9298023798844391161900) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 738675560972320788) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 3162479) (lf 9076680867865308987406) (lf 26939175854093)) (node (lf 12282388627) (lf 819754091852234768) (lf 9076870070726705397868) (lf 12282388627)) (node (lf 999913480043151502) (lf 7527091336166825705524) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15973843120) (lf 1130511269750145062) (lf 15973843120) (lf 15973843120))) (node (node (lf 118208171532435) (lf 734173611149213724) (lf 7674638250666331865110) (lf 118208171532435)) (node (lf 417835) (lf 9150359765465805717532) (lf 417835) (lf 417835)) (node (lf 122609976533143) (lf 8265105220901695832128) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147481) (lf 1130538759554515012) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1335435) (lf 3326231) (lf 9076861008551869251592) (lf 1335435)) (node (lf 12282290311) (lf 963869282075697204) (lf 891803991590617126) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 7896071241543333707806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338137) (lf 76969572261900) (lf 6510338137) (lf 6510338137))) (node (node (lf 5033271307) (lf 3211591) (lf 9076464695083194810382) (lf 5033271307)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 891820484265033796) (lf 61026049777679)) (node (lf 1663115) (lf 9150548925446248644652) (lf 1663115) (lf 1663115)) (node (lf 1108016365720617126) (lf 1062934734143586324) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3422740499) (lf 3416479) (lf 9076861011850404134926) (lf 3422740499)) (node (lf 93091568025196665124454420) (lf 1135007169977434128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712329) (lf 9150503893848021368884) (lf 1712329) (lf 1712329)) (node (lf 68727597867061) (lf 1130538757541249062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269899) (lf 900805692213452828) (lf 8707800033984021921814) (lf 1269899)) (node (lf 2056347) (lf 7527091322972686172188) (lf 2056347) (lf 2056347)) (node (lf 66526426865737) (lf 9298122893429356281928) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712122612) (lf 138002668650576) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 6493992581253686394892) (lf 11074084997)) (node (lf 11812503688) (lf 963875879145463872) (lf 891809487940681776) (lf 11812503688)) (node (lf 98531217821732469624815622) (lf 8265105202209998159902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1071941932861472780) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3359063) (lf 7305649321597894688782) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 774706000279355408) (lf 936857580050448454) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 7527091332868290822190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590604) (lf 1130517865746268182) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12147925139) (lf 95668450738192) (lf 936830091722686484) (lf 12147925139)) (node (lf 65424767508503) (lf 1008918473160097808) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 9298023804341949300790) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 1098975076504469552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 52228882882575) (lf 864780749256523806) (lf 7231916400593078714404) (lf 52228882882575)) (node (lf 16980123837) (lf 7822338307344378200092) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 9150593983432754987092) (lf 2056413) (lf 2056413)) (node (lf 909375) (lf 138005219033176) (lf 909375) (lf 909375)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 792710506137124876) (lf 4764852231)) (node (lf 59926672416781) (lf 963880284506996808) (lf 8781587024572645507120) (lf 59926672416781)) (node (lf 44535120453641) (lf 7822230229749414133804) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 137998239203342) (lf 7852597349) (lf 7852597349))) (node (node (lf 25839664226311) (lf 3408225) (lf 792711603501269006) (lf 25839664226311)) (node (lf 1450159) (lf 918828887084204048) (lf 1107999865461997648) (lf 1450159)) (node (lf 8707854109071898083468) (lf 9150485876150976970798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 891802896575283236) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 112163272884240) (lf 9076734914359372414996) (lf 30238650327059)) (node (lf 1107989974220161190) (lf 7084261378811794538524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1098999269653364884) (lf 9298276005921082507318) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 891820488761327684) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843393) (lf 864785697394393132) (lf 7674728330355460833316) (lf 1843393)) (node (lf 516143) (lf 7084324430306089467934) (lf 516143) (lf 516143)) (node (lf 6510321693) (lf 747682759421771784) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 6493884492663606050824) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 936823494652919816) (lf 548871)) (node (lf 15369281669) (lf 918841538044854318) (lf 7305703377987562766374) (lf 15369281669)) (node (lf 1630403) (lf 8264952079822667284510) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 1098963530357309448) (lf 794719) (lf 794719))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 936825695286984716) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 1135023662652096579) (lf 1062963868517138488) (lf 8707709976289488486540)) (node (lf 936859236700815496) (lf 9150485875051465343020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986864231) (lf 1130500273425743892) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398543) (lf 3482023) (lf 8707754993589701623822) (lf 44533509398543)) (node (lf 31339638579237) (lf 954862082686615568) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 7822284277342989189172) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15839396016) (lf 1130517866820010022) (lf 15839396016) (lf 15839396016))) (node (node (lf 7896026205551422750854) (lf 878296495806578716) (lf 7674728322658879438870) (lf 7896026205551422750854)) (node (lf 1548459) (lf 7527055294175667142684) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440164409) (lf 138001997561926) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 872488965) (lf 3473693) (lf 639588116658765836) (lf 872488965)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 9076689888258703278118) (lf 127005875364007)) (node (lf 117111478853765) (lf 7527172388865490616350) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1130511268005314572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3342663) (lf 675618013189423118) (lf 11476787339)) (node (lf 97318524510375) (lf 774704900767711248) (lf 936856481612562500) (lf 97318524510375)) (node (lf 59928820162635) (lf 9298276000423524368428) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361843598311496) (lf 1098963531162615828) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14161207443) (lf 3359103) (lf 6125057704176870785044) (lf 14161207443)) (node (lf 846776247694688404) (lf 963875879145439248) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 1130511270421233712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020038606868) (lf 918841536836894748) (lf 1107967979624792086) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 9297978754052024352796) (lf 4362575917) (lf 4362575917)) (node (lf 12691900403601495457864) (lf 7896161338824648720460) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056435) (lf 1071971070926241872) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 7674584201973245181964) (lf 13221601413)) (node (lf 11611234443) (lf 1008913531800387648) (lf 7305793455477668479024) (lf 11611234443)) (node (lf 127008023060679) (lf 9298167906335885885470) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 698139315632504846) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3211609) (lf 9002749776382260445198) (lf 112711552835717)) (node (lf 35737416622125) (lf 864777994168942608) (lf 108858631192646) (lf 35737416622125)) (node (lf 114912724033677) (lf 9297978763947629002798) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1062934734277804054) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312389) (lf 100066497314832) (lf 7674728321559367811092) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 1008922871206674448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 9150485880549023481910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618382004) (lf 107762541953080) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 792723701350400036) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 9298077833243826683932) (lf 12684992669) (lf 12684992669)) (node (lf 2056415) (lf 9298167937122211463254) (lf 2056415) (lf 2056415)) (node (lf 1024065) (lf 138004682096744) (lf 1024065) (lf 1024065)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 9076590794773249785868) (lf 9597689991)) (node (lf 90673421184014633310388236) (lf 1135017070347386952) (lf 1098975073886994480) (lf 90673421184014633310388236)) (node (lf 48933703852101) (lf 9297969755648862617644) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 1130512367651176462) (lf 7315693637) (lf 7315693637))) (node (node (lf 81604190059559036492267526) (lf 3162467) (lf 792711605648752654) (lf 81604190059559036492267526)) (node (lf 12953460909) (lf 1116987273641295888) (lf 1107999865462128720) (lf 12953460909)) (node (lf 16040730823) (lf 9150503890549486485550) (lf 16040730823) (lf 16040730823)) (node (lf 1958123) (lf 90170356072484) (lf 1958123) (lf 1958123))) (node (node (lf 10256777031044682629126) (lf 117660831105040) (lf 6493992586751244533782) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 7895918118056491204636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 107758045659163) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 352291) (lf 900827139401121836) (lf 891802892078989348) (lf 352291)) (node (lf 12953575583) (lf 7895981169550786134046) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 85221278416904) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 6493893499862860808200) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 882780300735184904) (lf 1204357)) (node (lf 1368103) (lf 1008913530592428078) (lf 936839987327336486) (lf 1368103)) (node (lf 46734412161093) (lf 7527091324072197799966) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 698139315498287116) (lf 778271) (lf 778271))) (node (node (lf 1122439) (lf 3547567) (lf 1107962482066784268) (lf 1122439)) (node (lf 61026184060971) (lf 1135024764781297750) (lf 6980042808) (lf 61026184060971)) (node (lf 114362699776136) (lf 8265060173910305767468) (lf 114362699776136) (lf 114362699776136)) (node (lf 7986798631) (lf 891797948303196180) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398537) (lf 3252619) (lf 936826794798612494) (lf 44533509398537)) (node (lf 64324987412501) (lf 1135006070465789968) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 9298023803242437673012) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 137999850209318) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220745) (lf 810737553593761820) (lf 7674737329858134196246) (lf 1220745)) (node (lf 1564843) (lf 9150368772665060474908) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 8265060189303468556360) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 1130533262130511942) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 6493920523659648335884) (lf 1409392645)) (node (lf 11208532105) (lf 1135007172595253302) (lf 8781587019075087368230) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 9298059819944828796958) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 936833944040112140) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3457357) (lf 675618016410648590) (lf 24740957888523)) (node (lf 105015240155279) (lf 864776894657298448) (lf 107759119564868) (lf 105015240155279)) (node (lf 44535388872717) (lf 7527082325669036064814) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130494776001740822) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 3506559) (lf 738671708655091732) (lf 46731190509587)) (node (lf 1098981675319459988) (lf 918844280247222288) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1130517867491098672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684861581) (lf 1008895937198424092) (lf 747687701855387684) (lf 12684861581)) (node (lf 4094074909) (lf 7896071240443822080028) (lf 4094074909) (lf 4094074909)) (node (lf 761939) (lf 8265105227498765598796) (lf 761939) (lf 761939)) (node (lf 139104664527037) (lf 16845176920) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 6494001588452941152268) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1135012670153392192) (lf 7674737344151785357360) (lf 1417261)) (node (lf 8486466154191170060422) (lf 7527055302971760164908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 738668406630473742) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3359067) (lf 7231871352502177021966) (lf 918828891447050372)) (node (lf 1369129474381430828) (lf 963857187447488528) (lf 1071965570348154950) (lf 1369129474381430828)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 1130537656955863062) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 105557613084688) (lf 7674737328758622568468) (lf 14295408773)) (node (lf 93696104730988573316399126) (lf 1117010363385823248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 8265060179407863906358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 16845045816) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 1116979577060089886) (lf 9076590807967389319204) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 9298113862040845713436) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 1130480481410842632) (lf 1728667) (lf 1728667)) (node (lf 8389599329) (lf 1071986464089030764) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 76971719983116) (lf 10134610055)) (node (lf 97318390292621) (lf 1008918477656555596) (lf 107758045659192) (lf 97318390292621)) (node (lf 48933166948361) (lf 9150404810258172526636) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 137998239465486) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3178857) (lf 882783596854050830) (lf 10671480971)) (node (lf 3557187603) (lf 864786790262095888) (lf 130849266532440) (lf 3557187603)) (node (lf 16040730767) (lf 9298113871936450363438) (lf 16040730767) (lf 16040730767)) (node (lf 1958063) (lf 1071946881670430756) (lf 1958063) (lf 1958063))) (node (node (lf 14429642899) (lf 123158389325840) (lf 7674584207470803320854) (lf 14429642899)) (node (lf 66524816023605) (lf 6420241642551826022428) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426780905495) (lf 7896125303430559924288) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117028512710705334) (lf 138001863475268) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1400995) (lf 954857684640227372) (lf 9076689887159191650340) (lf 1400995)) (node (lf 864796144030826654) (lf 6641611579735509680158) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 891797947497889800) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 639585920856735752) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 936823495189987336) (lf 1204359)) (node (lf 10847144912192639614982) (lf 864790088998453300) (lf 882796792335859750) (lf 10847144912192639614982)) (node (lf 97926681115943860034904130) (lf 9297978755151535980574) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14967038111) (lf 747682759690207244) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490004101) (lf 3260741) (lf 6493920524759159963662) (lf 13490004101)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 135247849914424) (lf 25841409253391)) (node (lf 1679563) (lf 8265096202707324796972) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 85222083985428) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 78072305614862) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 954863182198259728) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 9298059832039456702516) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 1130534359494672422) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 864780749122306076) (lf 8781541974282720559126) (lf 253979)) (node (lf 1466523) (lf 8264952078723155656732) (lf 1466523) (lf 1466523)) (node (lf 66526963769431) (lf 9150539933640156676168) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 1130537660177088582) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 6493929530858903093260) (lf 4630683653)) (node (lf 11812520100) (lf 918839882200670272) (lf 1071947978161979430) (lf 11812520100)) (node (lf 1630279) (lf 7896161313535881281566) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 137998105247756) (lf 942183) (lf 942183))) (node (node (lf 42334217707533) (lf 3375445) (lf 6125057700878335901710) (lf 42334217707533)) (node (lf 131403384938639) (lf 963856087935844368) (lf 1062957271447568452) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 9150395804158429397038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1130511268676403222) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182836931262867980292) (lf 86865915133968) (lf 792714902036152340) (lf 10182836931262867980292)) (node (lf 65424767508531) (lf 1117002666804314128) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 138000521297968) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506572181645) (lf 1134996726765027356) (lf 747687704002871332) (lf 121506572181645)) (node (lf 8389107741) (lf 7527172387765978988572) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955020955674) (lf 9298167931624653324364) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1139548160517701820) (lf 138004682096728) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 792710503989641228) (lf 2617319431)) (node (lf 59926403964965) (lf 918844286085726280) (lf 9002902917461288992816) (lf 59926403964965)) (node (lf 57729259987013) (lf 9297942734051098345516) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 792711602964226062) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3490139) (lf 747675610448707598) (lf 1171471)) (node (lf 11879702701) (lf 783720896249823248) (lf 9076870049835984470086) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 7527172397661583638574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 792723704772952100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136348821) (lf 109955995164688) (lf 9076689878363098628116) (lf 117110136348821)) (node (lf 105015642742935) (lf 1135043453861691408) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8265105215404137693238) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 138004547862584) (lf 7986896951) (lf 7986896951))) (node (node (lf 1581215) (lf 783720904101576748) (lf 90165859516452) (lf 1581215)) (node (lf 4228309039) (lf 9150593952646429409308) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1130484879457419272) (lf 1810525) (lf 1810525)) (node (lf 1729450434685042752) (lf 1130538762238869612) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 7305793435686459179020) (lf 13355901063)) (node (lf 130304007577765) (lf 1135019264605519939) (lf 1107993268392067128) (lf 130304007577765)) (node (lf 57729796874249) (lf 7822284272944942678060) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1071941932995690510) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3309929) (lf 7674728318260832927758) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 963865983540641808) (lf 1108015258624950360) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 9150593962542034059310) (lf 14966907023) (lf 14966907023)) (node (lf 16040960177) (lf 792724804284579878) (lf 16040960177) (lf 16040960177))) (node (node (lf 12282159239) (lf 136352529055760) (lf 9076536757075279380502) (lf 12282159239)) (node (lf 1405189058732695604) (lf 7527046286976412385308) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 103367511432038389123694614) (lf 7896161332227578953792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440393833) (lf 1130534361507938372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773132750418740527108) (lf 1116987273641484332) (lf 8781587017975575740452) (lf 10773132750418740527108)) (node (lf 12953575601) (lf 8264925058224903012382) (lf 12953575601) (lf 12953575601)) (node (lf 16980353237) (lf 85221278679048) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 7674638242969750470664) (lf 155653)) (node (lf 15369347237) (lf 900815593925050414) (lf 1107975676206186532) (lf 15369347237)) (node (lf 614467) (lf 7527082316872943042590) (lf 614467) (lf 614467)) (node (lf 9298167940976408625308) (lf 1130533257969762312) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 40133315338245) (lf 3473723) (lf 891789697939456012) (lf 40133315338245)) (node (lf 6936768500368374268044) (lf 1117009263874179139) (lf 1107994367903711288) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 7527172396562072010796) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 747682760227078164) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898509) (lf 3244399) (lf 7674737325460087685134) (lf 44531361898509)) (node (lf 16308953267) (lf 864790088797028368) (lf 9076897092324469669996) (lf 16308953267)) (node (lf 1071971074081079438) (lf 8264961099116549947444) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130857723101360) (lf 891803996086911014) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 118209782145171) (lf 711654507528044572) (lf 891795194289520662) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 9297933718055750565916) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804116066455) (lf 9150548936441364922432) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147449) (lf 936857584546742342) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1597579) (lf 3375389) (lf 6051171644292049518604) (lf 1597579)) (node (lf 15503646887) (lf 1008905279020367907) (lf 891803992664358950) (lf 15503646887)) (node (lf 117111747322053) (lf 8265006123018195828766) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332555800657) (lf 85221546852364) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9597722763) (lf 3227975) (lf 6051207674188580175886) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 1135043456478969976) (lf 891820485338775620) (lf 91276186993368266130636814)) (node (lf 15772246155) (lf 9298122878036193493036) (lf 15772246155) (lf 15772246155)) (node (lf 1621361843598311524) (lf 1130533258775068692) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10134659219) (lf 3473789) (lf 6051207677487115059220) (lf 10134659219)) (node (lf 134702322573477) (lf 900825483422728208) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843409) (lf 9298077846437966217268) (lf 1843409) (lf 1843409)) (node (lf 66528305913909) (lf 96767425577008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 900827138327379996) (lf 8781587010278994346006) (lf 1286173)) (node (lf 9224227824150015983770) (lf 7822239228152575868956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 2040054) (lf 114359612014672) (lf 2040054) (lf 2040054)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 738667308461096972) (lf 13221568645)) (node (lf 1400875) (lf 963877535526600768) (lf 936845484885475376) (lf 1400875)) (node (lf 14430052551) (lf 9150548917749667250206) (lf 14430052551) (lf 14430052551)) (node (lf 1990885) (lf 1130537656284774412) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3408215) (lf 7674584203072756809742) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 783713199668314128) (lf 936857581124190278) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 7896026214343152943150) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 137998776336406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295408787) (lf 107214061027344) (lf 81369766494228) (lf 14295408787)) (node (lf 30239992635415) (lf 1117004865827602448) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 7822320307239519846454) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 1130537658700693552) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551816850382935736334) (lf 864777994370547742) (lf 7305703376888051138596) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 7896125283639350624284) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 9298167936022699835476) (lf 1810587) (lf 1810587)) (node (lf 1720439936224313406) (lf 129752774836328) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 2617434119) (lf 3178801) (lf 792710507210866700) (lf 2617434119)) (node (lf 59926403915789) (lf 1008916278633300040) (lf 9076734929752535203888) (lf 59926403915789)) (node (lf 57730333745223) (lf 7896017206044386557996) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 882790748645785614) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 3473761) (lf 7231916388498450808846) (lf 25840603766799)) (node (lf 12953460911) (lf 954857684640038928) (lf 1062963868517335120) (lf 12953460911)) (node (lf 14027415751) (lf 9298059828740921819182) (lf 14027415751) (lf 14027415751)) (node (lf 7449960495) (lf 1130512369127571492) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650327047) (lf 116553870237712) (lf 81370840498196) (lf 30238650327047)) (node (lf 1107989974220161174) (lf 7379409283991684235292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098995421161226388) (lf 7527172407557188288576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775440087) (lf 1130512371275055172) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 123158188507292) (lf 864785690951942188) (lf 882795692824231972) (lf 123158188507292)) (node (lf 516127) (lf 7379472335485979164702) (lf 516127) (lf 516127)) (node (lf 6241820749) (lf 1130494775062216712) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 630578718380752904) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 963877534318641198) (lf 7674638259462424887334) (lf 99517413499013)) (node (lf 1663171) (lf 9150395795362336374814) (lf 1663171) (lf 1663171)) (node (lf 6510338079) (lf 1130537656016338952) (lf 6510338079) (lf 6510338079))) (node (node (lf 1188989884648439812) (lf 3408193) (lf 76972793987084) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 1071971067906097208) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 9298059827641410191404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927751) (lf 137998641856532) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175837705) (lf 3359091) (lf 8781541969884674048014) (lf 26939175837705)) (node (lf 31339638579221) (lf 963869282075574288) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 7896071253637961613364) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 91269867700262) (lf 1990771) (lf 1990771))) (node (node (lf 1237141) (lf 783715955829489692) (lf 882787996242837526) (lf 1237141)) (node (lf 1548443) (lf 7822203199355556839452) (lf 1548443) (lf 1548443)) (node (lf 1108003719927611542) (lf 9298276011418640646208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131113) (lf 108862053875782) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 7674485122781442850828) (lf 1409359877)) (node (lf 127005338427527) (lf 864791188510081078) (lf 936839987864404006) (lf 127005338427527)) (node (lf 125908377247941) (lf 7896107270340352737310) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321425) (lf 891797947766325260) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3457353) (lf 7305586271203111387150) (lf 13624270987)) (node (lf 97318524510351) (lf 783712100156669968) (lf 8707800059272789360708) (lf 97318524510351)) (node (lf 42336231399437) (lf 6715425586424339398702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361843598295112) (lf 1107970730417373204) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 738671706507608084) (lf 7748434236364146507923)) (node (lf 1098981675319574692) (lf 1008911876090232848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150867) (lf 9150548929844295155764) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 891809493645049904) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020038606860) (lf 954848888547205148) (lf 1107967979624923158) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 7379562406379015110684) (lf 4362575901) (lf 4362575901)) (node (lf 12691900407449987498056) (lf 8265096220299510841420) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056427) (lf 1130534362313244752) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 738667310608580620) (lf 11074183301)) (node (lf 15772000427) (lf 1116998268757737507) (lf 7674728336952530599984) (lf 15772000427)) (node (lf 15503909063) (lf 9298275992726942973982) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 1130484879860072462) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3277145) (lf 9076536752677232869390) (lf 112711552966797)) (node (lf 26941189365777) (lf 900806791724777488) (lf 1071965570348023878) (lf 26941189365777)) (node (lf 130306960662733) (lf 7379562416274619760686) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1130533258909286422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12147990677) (lf 100060054863888) (lf 882786896731209748) (lf 12147990677)) (node (lf 93696104730989123407855638) (lf 1117009263874179088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 9298059833138968330294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9150688575524852891828) (lf 138001863180344) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86441664369572064459407374) (lf 918821190502998046) (lf 8707655926492527198244) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 7896161312436369653788) (lf 16980091053) (lf 16980091053)) (node (lf 1826971) (lf 9298276023513268551766) (lf 1826971) (lf 1826971)) (node (lf 991329) (lf 138005084799080) (lf 991329) (lf 991329)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 882782497342423052) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 954875276826345539) (lf 9076861030542101807152) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 7084369473998944649260) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 936833944174329870) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 792711606722494478) (lf 9961448974183116652550)) (node (lf 1581233) (lf 1135001672419213328) (lf 9076861048134287851600) (lf 1581233)) (node (lf 14027382927) (lf 9298077843139431333934) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 137999715860516) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777044238822162438) (lf 123151745048592) (lf 738672806019235862) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 8264852999531353325596) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 9150485886046581620800) (lf 65426915254343) (lf 65426915254343)) (node (lf 1117028513516142806) (lf 107762542116932) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 417827) (lf 918828892922937388) (lf 891802893152731172) (lf 417827)) (node (lf 12819292335) (lf 8264916051025648255006) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 137997836550152) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 639585917635510280) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 7674737322161552801800) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1135002774548742190) (lf 1107976775717552166) (lf 10846928735012479320070)) (node (lf 42336097181701) (lf 7896026205547059920926) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101321431) (lf 1130484879725854732) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490004103) (lf 3178821) (lf 9076861010750892507148) (lf 13490004103)) (node (lf 26941189316623) (lf 1117015860944044067) (lf 134148203937848) (lf 26941189316623)) (node (lf 1663051) (lf 9150503889449974857772) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035244958226898321416) (lf 3277175) (lf 8781587005880947834894) (lf 10035244958226898321416)) (node (lf 31339638464533) (lf 864791188308672528) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 7527172400960118521908) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 1062940781927301158) (lf 16443662547) (lf 16443662547))) (node (node (lf 10067542152) (lf 819744752848519196) (lf 891795195497594902) (lf 10067542152)) (node (lf 1564827) (lf 9297942725255005323292) (lf 1564827) (lf 1564827)) (node (lf 48934106603593) (lf 9150503904843137646664) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121032793) (lf 1071965573368102982) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 666609714423037964) (lf 2483134469)) (node (lf 11879637129) (lf 900825483422752832) (lf 9002947947960004640806) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 8265060166213724373022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1130517865075179532) (lf 876645) (lf 876645))) (node (node (lf 42334217674763) (lf 3490125) (lf 8707538820807587446798) (lf 42334217674763)) (node (lf 131403519221903) (lf 900805692213133328) (lf 1062957271447437380) (lf 131403519221903)) (node (lf 59928820162573) (lf 7822230230848925761582) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 792718756635082774) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465157) (lf 3342721) (lf 738671709728833556) (lf 29139004465157)) (node (lf 1499191) (lf 954873077803057168) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9298276004821570879540) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 96767425839152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345229) (lf 1008892084880957468) (lf 7231871364596804927524) (lf 14832345229)) (node (lf 8389107765) (lf 8265006121918684200988) (lf 8389107765) (lf 8389107765)) (node (lf 761931) (lf 9150548943038434689100) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 129752774836312) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3375405) (lf 747674507715854348) (lf 1105927)) (node (lf 26941055131685) (lf 1135012667535679552) (lf 891809489148756016) (lf 26941055131685)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 738675560569667598) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707914) (lf 3391835) (lf 7305658328797149446158) (lf 918828892453707914)) (node (lf 1369121227842879504) (lf 1008893184392282128) (lf 1098987168515031110) (lf 1369121227842879504)) (node (lf 121509793800333) (lf 8265006131814288850990) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 1107970730551590934) (lf 16980484301) (lf 16980484301))) (node (node (lf 14295670933) (lf 107215269134352) (lf 891794095985967124) (lf 14295670933)) (node (lf 100617327796375) (lf 1135024762163740688) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 9150503894947532996662) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 10402725944) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302685) (lf 1134996726899245086) (lf 882795691481956388) (lf 1302685)) (node (lf 4362592303) (lf 8265105201110486532124) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 698136016694919176) (lf 2056395) (lf 2056395)) (node (lf 8389599297) (lf 1099008061853302892) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 1062926485121597452) (lf 11208351879)) (node (lf 130303739125925) (lf 1008918473160097859) (lf 107759119401016) (lf 130303739125925)) (node (lf 57729259970569) (lf 9297978762848117375020) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 85221681463310) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3211625) (lf 891790796243009550) (lf 11745222795)) (node (lf 7717953587) (lf 900815587817930768) (lf 134148204068952) (lf 7717953587)) (node (lf 16040681671) (lf 8265105211006091182126) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 1098968479434702884) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546503) (lf 136347495194640) (lf 738672808166719510) (lf 10671546503)) (node (lf 1405158271937331252) (lf 6641602571436743295004) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103367511432038939215151174) (lf 8265060184905422045248) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 1062957274601717828) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 1008900885470511148) (lf 936838888352776228) (lf 1466531)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 1130512367248523272) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 6493920521460625080328) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 936823496263729160) (lf 1335431)) (node (lf 12282355879) (lf 878307492533633076) (lf 882796793409601574) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 7379562407478526738462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 1130494775330652172) (lf 1826975) (lf 1826975))) (node (node (lf 1646729) (lf 3293509) (lf 7231790287708884205582) (lf 1646729)) (node (lf 61026049810471) (lf 1135030259721961507) (lf 1108015258624950328) (lf 61026049810471)) (node (lf 15772262603) (lf 9150539918246993887276) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 137998642118676) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 1071934784022446094) (lf 10035389090457605734408)) (node (lf 93089501971846011145191444) (lf 963870381587218448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 7822338320538517733428) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 1098969578946330662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 864776894858919964) (lf 9076689879462610255894) (lf 1286299)) (node (lf 2056371) (lf 9150395794262824747036) (lf 2056371) (lf 2056371)) (node (lf 66526426882121) (lf 9298113886230101524552) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712122612) (lf 1107994370387132486) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 675616913677795340) (lf 4630814725)) (node (lf 96768164659336) (lf 918841539252813888) (lf 1107976775717814310) (lf 96768164659336)) (node (lf 12027736550504451858498) (lf 8265096195010743402526) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 843843) (lf 85221547245580) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3391829) (lf 6493992582353198022670) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 1008892084880637968) (lf 1098986069003403332) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 9297969756748374245422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930564993069) (lf 891797948437413910) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10182981046450943836164) (lf 94568939094032) (lf 7305703368091958116372) (lf 10182981046450943836164)) (node (lf 34638441930775) (lf 1135017065582231568) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972369477) (lf 7896071254737473241142) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 1062946279485440048) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117414155484147122316) (lf 1134992876326379548) (lf 747687705076613156) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7822320292945868685340) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 9298276018015710412876) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 134150821412952) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 7231916387398939181068) (lf 4764803079)) (node (lf 59926403964941) (lf 918844280247222339) (lf 936845485422542896) (lf 59926403964941)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 792718756098211854) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3539291) (lf 8781397854696597929998) (lf 17043571204107)) (node (lf 106114751783085) (lf 810742494416699408) (lf 114356189331536) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 7822320302841473335342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1130500274499485732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283269) (lf 109964249595920) (lf 936830092259754004) (lf 117110136283269)) (node (lf 135802505322663) (lf 6346391615862070296604) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 9150548930943806783542) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 138004682096696) (lf 7986667575) (lf 7986667575))) (node (node (lf 1843359) (lf 878297596391964716) (lf 90166933258276) (lf 1843359)) (node (lf 4228309023) (lf 9298167905236374257692) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 698140414741495816) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 1130538762373087342) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3309881) (lf 7674728317161321299980) (lf 13356032135)) (node (lf 103915728511117) (lf 1135019269370642508) (lf 936857579513495608) (lf 103915728511117)) (node (lf 57730333745161) (lf 7896071249239915102252) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3342697) (lf 882783598196326414) (lf 11745353871)) (node (lf 12282405043) (lf 1008901980485435408) (lf 1108019656671527000) (lf 12282405043)) (node (lf 16040648847) (lf 9298167915131978907694) (lf 16040648847) (lf 16040648847)) (node (lf 16040730801) (lf 1130500274633703462) (lf 16040730801) (lf 16040730801))) (node (node (lf 14429642887) (lf 138549404860432) (lf 7305658333195195957270) (lf 14429642887)) (node (lf 499763) (lf 7822194192156302082076) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 8265096213702441074752) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393817) (lf 1098986071620747332) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10773348923200854310916) (lf 1135001675037114412) (lf 9002947946860493013028) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 9150368773764572102686) (lf 12953559217) (lf 12953559217)) (node (lf 14832803997) (lf 137997836812296) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 7674584199774221926408) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3162383) (lf 792708307113869320) (lf 155655)) (node (lf 12148056197) (lf 900827139535339566) (lf 1107975676206317604) (lf 12148056197)) (node (lf 680003) (lf 7822230222052832739358) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 1071941932593037320) (lf 1826911) (lf 1826911))) (node (node (lf 1188959098322862084) (lf 3506491) (lf 891789699013197836) (lf 1188959098322862084)) (node (lf 8707709976289488486564) (lf 1117009268907638868) (lf 114355115524152) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854089) (lf 3285391) (lf 891790797451083790) (lf 26939175854089)) (node (lf 8929043885775664726162) (lf 900818886352863248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065159822) (lf 7379562419573154644020) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 130857723101360) (lf 1130512369261789222) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 118208171532423) (lf 774708756574732316) (lf 936831191234314262) (lf 118208171532423)) (node (lf 1564861) (lf 6641611578635998052380) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951430) (lf 9298122889031309770816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295513) (lf 1130517868967493702) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 6124958620587021942796) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1008905283517022260) (lf 8781541983078813581350) (lf 15503515783)) (node (lf 125907840344261) (lf 9150449838557864919070) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321753) (lf 137998104985612) (lf 6510321753) (lf 6510321753))) (node (node (lf 11476770955) (lf 3260743) (lf 6124994650483552600078) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1135043453861691459) (lf 8781541999571487998020) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9150593961442522431532) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 1071941933398343700) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161191059) (lf 3506557) (lf 7674521155976508391444) (lf 14161191059)) (node (lf 134702859460773) (lf 918839882200645648) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 8265096207105371308084) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 138000520904752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020865789331144716) (lf 918823944650850332) (lf 9002947939163911618582) (lf 10478020865789331144716)) (node (lf 1548349) (lf 7896026204447548293148) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438565960) (lf 9298167929425630068808) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2040052) (lf 138002668781648) (lf 2040052) (lf 2040052)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 7231862344203410636812) (lf 10000375941)) (node (lf 3154485291) (lf 1008911880586788928) (lf 1098975073886732336) (lf 3154485291)) (node (lf 15503794375) (lf 9298122870339612098590) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 1107970729880502284) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3424599) (lf 738668410120208398) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 810734797835190288) (lf 8781587036667273412678) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 8264961095818015064110) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484331) (lf 85222218334230) (lf 16980484331) (lf 16980484331))) (node (node (lf 99516339626131) (lf 98966985670672) (lf 1107966880112902164) (lf 99516339626131)) (node (lf 65424633258007) (lf 1135019264605519888) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 7896107283534492270646) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513108) (lf 1107982275759226928) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960965571011592206) (lf 900809546275553310) (lf 7674638258362913259556) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 8265060165114212745244) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 9298276022413756923988) (lf 1827027) (lf 1827027)) (node (lf 1024121) (lf 138004547862632) (lf 1024121) (lf 1024121)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 8781442889593360089100) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 1008916274136809539) (lf 96764003287088) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 8264952087519248678956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1130511268139532302) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 3514795) (lf 7305703364793423233038) (lf 25840603750411)) (node (lf 12953460909) (lf 963864884028997648) (lf 1071971067906293840) (lf 12953460909)) (node (lf 14027415695) (lf 7822338317239982850094) (lf 14027415695) (lf 14027415695)) (node (lf 7449927727) (lf 936838892849070116) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 116561319460880) (lf 9076861015148939018260) (lf 47832447049751)) (node (lf 1107986125593821334) (lf 7526983236581629083676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440055) (lf 936856485035114564) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 878307491996762156) (lf 882795693897973796) (lf 303139)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 8389369941) (lf 792718755695558664) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 7674476113383164837896) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 7674728314962298044424) (lf 1106053)) (node (lf 125906229502117) (lf 1008901984982138926) (lf 792724799788285990) (lf 125906229502117)) (node (lf 1728707) (lf 9297969747952281223198) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 1130538755527983112) (lf 778327) (lf 778327))) (node (node (lf 1188989885118226438) (lf 3473729) (lf 1062926485121859596) (lf 1188989885118226438)) (node (lf 8707709976289488437388) (lf 1008923977362178134) (lf 1098992666072973368) (lf 8707709976289488437388)) (node (lf 110514207752328) (lf 7822338316140471222316) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449927719) (lf 882790749048438804) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3195253) (lf 9076689875064563744782) (lf 44531361882121)) (node (lf 29140480991253) (lf 1008905279020367888) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 8265006135112823734324) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 137999850078246) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659209) (lf 783712101566103580) (lf 882787997316579350) (lf 10134659209)) (node (lf 2056381) (lf 7895990175650529263644) (lf 2056381) (lf 2056381)) (node (lf 1108007568553853078) (lf 7822338331533634011208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077785) (lf 138001997692998) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 9076437672385918910476) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 936839988938145830) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 8265042151815214858270) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 1130512367516958732) (lf 15101305041) (lf 15101305041))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7674521152677973508110) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 810733698323546128) (lf 9002947964452679057476) (lf 97318524477583)) (node (lf 59928551710733) (lf 7084360467899201519662) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 1130538756333289492) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3408255) (lf 7305649324896429572116) (lf 1220629)) (node (lf 1098981675319574676) (lf 1116998268757737488) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16309199059) (lf 9298122882434240004148) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 1130512369932877872) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85837127663780156267462668) (lf 963856087936163868) (lf 9076861016248450646038) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 7527136358968959959068) (lf 8389140541) (lf 8389140541)) (node (lf 12691900407449987481672) (lf 9150539935839179931724) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2072701) (lf 1130538760359821392) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 738667311682322444) (lf 13221666949)) (node (lf 11745452171) (lf 1116998268757762112) (lf 882802289893998640) (lf 11745452171)) (node (lf 14430036103) (lf 6641611587432091074604) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 698140415144149006) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3293529) (lf 6494001589552452780046) (lf 774704907278172292)) (node (lf 35737416622097) (lf 918821190502694928) (lf 1107994367903858758) (lf 35737416622097)) (node (lf 121510062301325) (lf 7527136368864564609070) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 1071941933532561430) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295474325) (lf 107214597963792) (lf 882786897804951572) (lf 14295474325)) (node (lf 93696104703966975552176150) (lf 1135023662652096528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 7822338321638029361206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298262528114529304756) (lf 138001997414456) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546511) (lf 954849988058832926) (lf 8781442902787499622436) (lf 10671546511)) (node (lf 16980091037) (lf 8265096193911231774748) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 9298276029010826690656) (lf 1728715) (lf 1728715)) (node (lf 991297) (lf 135250333057128) (lf 991297) (lf 991297)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 891789696731381772) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 963882476215304259) (lf 891820483057057848) (lf 90673421238057828838834188)) (node (lf 44535120437257) (lf 7896026213243641315372) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1130517865209397262) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 8781442890692871716878) (lf 9961448981879698046982)) (node (lf 1466419) (lf 810743593928343568) (lf 9076870055333542608976) (lf 1466419)) (node (lf 16040845521) (lf 8265096203806836424750) (lf 16040845521) (lf 16040845521)) (node (lf 1958119) (lf 90170356203556) (lf 1958119) (lf 1958119))) (node (node (lf 10671546515) (lf 123156241842192) (lf 7231862349700968775702) (lf 10671546515)) (node (lf 66524279136309) (lf 9150296715071022415900) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 9298059838636526469184) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117028513516142774) (lf 138001863344196) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1351843) (lf 918828887084392492) (lf 8707755005684329529380) (lf 1351843)) (node (lf 12819292319) (lf 9150359766565317345310) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 882790748243132424) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 7674485120582419595272) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 891787498916200456) (lf 1597573)) (node (lf 10847144912193109418018) (lf 1135002771931029550) (lf 7305793449980110340134) (lf 10847144912193109418018)) (node (lf 55531042086981) (lf 8264961087021922041886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843423) (lf 698140415009931276) (lf 1843423) (lf 1843423))) (node (node (lf 1122437) (lf 3195205) (lf 6051198666989325418510) (lf 1122437)) (node (lf 61026184060967) (lf 1117015863829921888) (lf 135247849783352) (lf 61026184060967)) (node (lf 7181279307) (lf 9298077842039919706156) (lf 7181279307) (lf 7181279307)) (node (lf 16577847527) (lf 936833944576983060) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389073414974177288) (lf 3342711) (lf 9002947934765865107470) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 900819985864507408) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513262256791060552) (lf 8265042163909842763828) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662515) (lf 1130533259983028262) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 819740898585133084) (lf 891795196571336726) (lf 1269787)) (node (lf 2056383) (lf 7084360458003596869660) (lf 2056383) (lf 2056383)) (node (lf 66526426882133) (lf 9298077857433082495048) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032761) (lf 1130534361642156102) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 7674512144379207122956) (lf 4630618117)) (node (lf 11879620745) (lf 900827140743299136) (lf 9076734924254977064998) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 9150503881753393463326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 76971719745548) (lf 942181) (lf 942181))) (node (node (lf 24740957921293) (lf 3178833) (lf 8781325797102559870990) (lf 24740957921293)) (node (lf 96218744414351) (lf 918820090991050768) (lf 1071964470836396100) (lf 96218744414351)) (node (lf 59928551661581) (lf 7896017207143898185774) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130500273559961622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509573) (lf 89620666875920) (lf 7305658332095684329492) (lf 46731190509573)) (node (lf 31339772796967) (lf 963880277192015888) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 7379562420672666271798) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028053) (lf 138000521166896) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832607389) (lf 1116978477548462108) (lf 7305658340891777351716) (lf 14832607389)) (node (lf 4094009373) (lf 9150449837458353291292) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 9298122895628379537484) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 138004547862616) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 7231871351402665394188) (lf 1006706695)) (node (lf 59926672416811) (lf 1135014321366990912) (lf 891809490222497840) (lf 59926672416811)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 747682759824424974) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 7674593210272011567118) (lf 7527046286980775231620)) (node (lf 1369129474381430800) (lf 1116979577059786768) (lf 1107994367903989830) (lf 1369129474381430800)) (node (lf 130305886822541) (lf 9150449847353957941294) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 1130538756467507222) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516339626117) (lf 109955994902544) (lf 891794097059708948) (lf 99516339626117)) (node (lf 135801968418983) (lf 1117015860944044048) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 9298077847537477845046) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 16845176888) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953313437) (lf 1134993975838007326) (lf 891802890870915108) (lf 12953313437)) (node (lf 4362592287) (lf 9150548916650155622428) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1130481580922486792) (lf 1663131) (lf 1663131)) (node (lf 8389402689) (lf 1130537662727225452) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 1098955282677432332) (lf 13355835527)) (node (lf 103915728511141) (lf 1117004865827602499) (lf 1062957271447273528) (lf 103915728511141)) (node (lf 57730333810761) (lf 7379562415175108132908) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 137998239596558) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3228009) (lf 936826793187803150) (lf 96217938911367)) (node (lf 3691405331) (lf 918829986595848208) (lf 135247849914456) (lf 3691405331)) (node (lf 13624729743) (lf 9150548926545760272430) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 1107975676205760539) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282224791) (lf 136350381572112) (lf 738672809240461334) (lf 12282224791)) (node (lf 1405189058262908980) (lf 7084324429206577840156) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 103366625961301253300994070) (lf 9150503900445091135552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 1130533261996294212) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1008900880973979692) (lf 936838889426518052) (lf 1351717)) (node (lf 4362543153) (lf 7379481342685233922078) (lf 4362543153) (lf 4362543153)) (node (lf 15101304989) (lf 936833943771676680) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 7674512142180183867400) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 9002947931467330224136) (lf 1597575)) (node (lf 11745419399) (lf 918833285130903604) (lf 9076680881059448520742) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 7527136360068471586846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 792710503452598284) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3342661) (lf 7305577264003856629774) (lf 1138699)) (node (lf 61026049810447) (lf 1135030262339436640) (lf 1108019656671526968) (lf 61026049810447)) (node (lf 13758980235) (lf 9298113870836938735660) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 85222084116500) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3375485) (lf 1107963581578280974) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1008906378532012048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712333) (lf 7896125296833490157620) (lf 1712333) (lf 1712333)) (node (lf 2007157) (lf 1130537658029604902) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 878307490923020316) (lf 936831191771381782) (lf 1302683)) (node (lf 1400987) (lf 9297969746852769595420) (lf 1400987) (lf 1400987)) (node (lf 53332287332425) (lf 8265105225299742343240) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712122612) (lf 1130538759688732742) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 7231799293808627335180) (lf 9463472261)) (node (lf 11141415048) (lf 954868679756505152) (lf 1107976775717945382) (lf 11141415048)) (node (lf 12027664485213765386246) (lf 9150539910550412492830) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 106994141370981130044981282) (lf 137998105378828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 738668407972724750) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1116978477548142608) (lf 9003074065242245660740) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 7084369475098456277038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162339885) (lf 1130512368188047382) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10182981059645083369476) (lf 94562496643088) (lf 7674638249566820237332) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 954875276826345488) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 8265006136212335362102) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641074869) (lf 1130533260654116912) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 1135014318951071772) (lf 9076545771971115532324) (lf 1302559)) (node (lf 12953559213) (lf 8265042150715703230492) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 9150548947436481200212) (lf 1810643) (lf 1810643)) (node (lf 974959) (lf 138005084799064) (lf 974959) (lf 974959)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 7305703363693911605260) (lf 1543626759)) (node (lf 26941055082509) (lf 918844288233209928) (lf 936845486496284720) (lf 26941055082509)) (node (lf 48933703852103) (lf 7379508371979579588652) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 1130500273023090702) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226315) (lf 3318163) (lf 9002758783581515202574) (lf 25839664226315)) (node (lf 11879702701) (lf 864785690750451728) (lf 1062963868517204048) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 7896107279136445759534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 90170355810340) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 112161125400592) (lf 936830093333495828) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 6641539521041959993372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 9150593966940080570422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113038991888536552793096246) (lf 138005084799032) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1581213) (lf 810742501865848876) (lf 1107975676205924388) (lf 1581213)) (node (lf 516151) (lf 9298275991627431346204) (lf 516151) (lf 516151)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 1130538762775740532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3326265) (lf 882782498684698636) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 963886881576763476) (lf 108857557303352) (lf 130304007577741)) (node (lf 99135164195684672269221896) (lf 8265006130714777223212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1130537656418992142) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3244397) (lf 882783599270068238) (lf 783713206178758790)) (node (lf 12148170899) (lf 1116988373152940048) (lf 1108015258624950376) (lf 12148170899)) (node (lf 16040845455) (lf 9298276001523035996206) (lf 16040845455) (lf 16040845455)) (node (lf 15906513073) (lf 137999849816102) (lf 15906513073) (lf 15906513073))) (node (node (lf 14429905047) (lf 138546787147792) (lf 7674593214670058078230) (lf 14429905047)) (node (lf 499755) (lf 7895981168451274506268) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 9150539929242110165056) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 1130537660042870852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348927598900822020) (lf 1135001672419401772) (lf 9076734923155465437220) (lf 10773348927598900822020)) (node (lf 106115624304816) (lf 9297942726354516951070) (lf 106115624304816) (lf 106115624304816)) (node (lf 16980353229) (lf 85221278810120) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 7305658325498614562824) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p40148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b40c5856b0b0a15fc22292370bb21e2c9c784371cfb19fc11f475b866a4d8427690d31cb2395c27484e50902102c86890d91cfa114c326869d21c21e2c3ad85d9025614e42aa87a30eba368273ec4811cae3964205857f0bb21d6e26388eb047d134e73e840b102e0cd4086810f00b6015c02a937b2432483478490d71e16073c15982ad056a13dc27d84d30316004c094812b074a17641fe81b703ca17c49c8870089a7016c08780571cfa043440b937b21ae020c90c818d2272484c916920d056a48cc27d84f71e163c24205856b0b0a15fc22292370bb21e2c9c784d324621d6c917539385ca0792269c67709a610c29c8c67709a610e29c7c53b0ab24d2c18c9234a6f7016c02b82e326f54dfe2fc85d89cfb205c086810f0106015c04080090002063473e937f21d2428488890f7056208c488a9113218a1e6c3419386a6ff0abc926925d26fe497a9a5c00700024d2a9c6c91d10294dfe15782bb24c63cc4799924505720adc0e7805503e20a4420592618f361a0c121805109ee13ec07a8027025204ac1d285d926fe498433086b10d521ba4479938b9236240a9bfc1b700a219fc2698281087208442f883bd03c939f640b810d05c64dfa73dce7d1cf617629c3c667062a4e1635481ff27034e2447a537f80aa1a842058057010213b48728e5f1cba426e240845309ca13a42bf85d9098e090c475c67f00a210d23adc68b0016002433086b10d5223cc3ef88eb0eb618fa44ec8df1139205e40b8335021e016402d805d00aa4dfc84d919326c245fa84dc10d021e020c02d805d00aa06349c09253244249f496181f1045e1a6c11892c721364b129c0c10f0106016c02b805526c2435c91691392426073c07f8021031615ac2c2937d0f1648da9bfc817066a0434041805900b6017402a934f26fe46048be81f1045e1a7c34d8231233a466c8cb9171270a46129bfc335102e4d3c02c805b00ae01549b090a789da429a9a7c10d0106016c02e8055031a4d3c9bf9381039e03fc010802309e6062c2b592cd2446484489b879926fb1514003800126f94b3602a8007000208bc34f8231259a4b2c940915725ae47b42a2878b062a4d2e09f934b0b554b3600480010cca4e1c96d91f1259a45649418789062a15142d581ff11964e2648e883ea70f4e1c93f91d7250a1e1c4235387a1364b3c8f593858f12211a84dc79b2136211c2a2912ea703020c02d805d00ae015486a9107213e43d40f8822f0a8a1a6c9c0910ca6ff020c02d805700aa4d8427684eb26fd4d3e02d805d00ae01549a7936126f713b48674817821e020c02c805b00ba015c40b938326ee4dec27684eb214e42dc11890b3214a42ac423935d8f3642c2423c6830cca0024000935d0d5202ec47e81fd0fe31fc44235383902e06349c1810f0106016c02b938521ae44e4909922d056a1514919909b245d4e1615882af222a428487b91110a8a426c8895383831a205c04180b100b6017402b852305564e0c86a91372446484415a8545244e426c91253838106017402b82b1055e443484f90f5220e15149c0d09b22110aae0c684110106016c02b808100aa139427684eb05564dfe868909921b243742a2909b21b50aae20581f105561a84229823102e6014c01380af834602ba9b6c5452135205e086810f00b2017402b936d021a043c041818d102e4dbe02e805721d2494c89f924524ba13f42a292632136497a40bc18d021a020c02e805726de205c9a7d0e7248644f492a84f30a8a496492b909b8016000433286830f364dfa40bc10d0106016c02b8055081613b486790e321d6426c350854508a615ac2c290f10f164d3c05c881721d94dbe0c6810d0106015c9b790ef8016000427684eb21c643ac84d90ed21de1e6c2a286650d064dfe354934308414df62d5934f1196247405c881502794dee85682af22f94de647c913b920e233240bc6650016001c0008421112e226c3f187e91196205c2d5813d0f3644ea9bbd0af055e45fa9bac5f30936147426d53738f92327a9b8c7c919194d962f785e3195120c69b28830a6df1044040848ea6db460c854d18109da42a29b5c1f1045d4da61df82e707fd4d9e07e82c2a6cb24b44704153828a054c01353638bf215829b0c1f10d4208ba9afc899100b244c402535d8d064d1a9adc907102d23fe48988fea6b31c4c3a3534ba69620529abc7a90f754d5648e8896918724b446148c7904e238a42bc92310ad1fce3f988c6a6a7227446f8844a6a30efc99a534f8016000420e934d8b56225c9a5c91d11954d26437891910514d1e00580010cca107c9a2c6a92687225c48e88f4a6831c5429c533f84920afa99ec6410edd4cee3fb8926a6731a5c3b7415d82ba10bc2b4533783e607d41d2533584920a2a999c38b057d4cc63d483cd0dbe1ef23fac7f510220462997c88d104f248c413532d84020f14142486d924621b2995c40d081e17624acc95d12b2009a994c52b0af14c9e17e932584920f141d25323833217bc0d553218cf610da98fc83d263b246c424531b8fbe23ac31f48619216218242ec92d10b94c6629685629243248c490531791164c564968830a62724cc41cc8e7107124ae496892aa6230f14143530f91e6246c47547f78fee20b2986c199016e06b4985c1192613209c491880ea60f4c1c64a80b915d54c1e05b80bd1689) (ReplayFast.packedGroup 6 0x13c427392431e5e3cb402a81cf056e062c0108129025603fc15c81b70aff0fd41bc887b0fd223e492b84c78d061aaa155c00b021a020c02e84c70556002c086805d24861e6492a42ab80160434041805d0556131e15784f30ad607c40c6817f259a4a9a15bc0ab056e03fa155c56b00160434041805d031a05fc89e925526fa492c95382bb01ea438213bc87710f61f7c3f4891111f204f63af86370d51002e09e84d3021e020c02d80570556131c86b9213245a1e640e7922d2426063489c80b10afe48bc27e923300aa4e149b691b92432002c13b80fe801713f4919936d24324e148dc867f00a207bc27d84f70816008405585830016111c47584370f6717e426f45838cfe01440f78f0b1e1209ec1088309213a14ec2a39391246a4d042ec400ba4663c2c91886b7001509de33f805103de3c2c784805505660ab407a82db272a08440948309074a427413b8547246915fe0e7922d2426063489c8f0b1e12102c02a856b0b0615fc0bf937d2432111427b85d9271e35142a392350cf610dc21880110c0217cc9c980fe898f04f402d805709da434486c84c70f36436a263c13d00ae016c27690d9031a42642698083098d13a639f87a2898f015c02d84eb21ba13a427290d11cae3964205808121b608fc9b690d30902014433f88eb26f6131c29d85d9213a155418c90de8eb71d6c91c878b247d1d6e3cd878924791a2e17e8362836f17640db83a4855704f4086810f00b6015c86784ed241909de33d805104ee0c9c108413da1360d541ad835f0d160aac350840b09a6043c0418057010201540048001031a05fc0bb8453027a43dc88c90a122221e2c11891130e1a431209ec0550012000415784fd01fe08c40d180ab0926440409e92ef23f6458494692e70e1b1a149c3413da202002400380010e1a450c8ec8f512512199c1d286830d5623d43f18815107e07fc0fe8309063602dc132928f027a4a2c33d853b0f661d6a386d1010012001c000870d22be47dc18a837710f21f8c40a883f027602dc0fd470da2021a0c35588f90fd221ec1bb870d22ba0c548fa470d8f7e43ca005c65d0e1a002a880d101250e4a243c39290a203440496e878b25d544063cd878925c543fe9c4887880171a0c00580090d62198431f930f0d5543ce8b1938523fd426e34582ab021e020c02b805526c20abc158823121ee445488990c5031a42849c291108d170aac0f884d3021a043c041805721d2426c92690f306be0d6c1aa9265248a3cc47998055031a05c489f925d0f1613f4931925f0d164e148e3867f00a24e5405583a50e0a1aac14088f904221fa4184887b06ed43ce155810d021e426c926805721d207c4041808100aa4d8415d82b70572497492292630522073c7988f330816498492f50ef8fd223342d5509d800e000491b8376a1370aac086810f010606349b742ab8d42020c02b8055213613b415590ef26c208c42058055031a05fc22984eb0902440487990ff21fa43049c2909ca1df0b8c84d42ab8d42102c02a82ab0a46114a872d307179202ec5c142aba13602c402a82ab02fe4d82155c4450555426e350840b021a015c040805509da397c72e90ef21364392877c057010604340c690eea20f241c43d475b8f4a1d42269c335021a043c041805900b6017402b805500120004269875b232642b48c0917d055e07c411786810d3e08c48ce919722e246143338789102f1aa447a87e3107e07f413286ff23311d6e19a805900b6015c02a875b230645fc9bb93608eb70cd402c805b00ae429c02c805d00ae01549b082e32151134e19a810d021e020c02d805d00ae0154269875b220a494c91082af03e208bc34d8231031a4b1c96291e924fa454c9c292c28eb7134c40b833500b6017402b8055220e485c86a81cf0eb603fc0c68011004244dc0c58e7d8ad6016c02e922300ae435427884e71e0e3c14040934b0bb214b473e937b88124dea9a5c05b00ba4844912879b0812131c9a5852308654d2e041805b00ba14ec2ac934b063248a23adc10d00b6017426991072416015c86a82ad0566073c7838f05066a015427384f10eb6062c094812b074a17641fe81b7836e18bc0f2475b89a6016c02e8057220e435440b9217021a482c07a9223056a489c0418055031a05cc89b9211272a46dc18a875b24494e5620481ef00a2009a883c4d3102e0cd4086808300ba015c02a8009000207c4883822f0d021a7c95390e7221e442411890c321ea199c3c4910b8d5223d43f1883f03fa099488552a783e20154117869b0d3e073c07f84f1031a0044010818b0b0e14b49ca92a3254e492c952914924de08c49c291e0a72b193c320937b8872146c21b510789a6043402e805726f6439c158910d00ba015c84fc18d213e43d49ca9106a2171bfc88553958106017402b82312212430c9c2c3150eb54dee02e84d3021a0abc7978f2d102e492c15d82b9056e073c19a808300aa001c000818d227a490c92a84e709e203d4870818b025204ac1d285d9036e18bc26381e507ea0f0c302853b0ab21e6492d831906f648de09f938d10f1438692a9243031a44f4204925903e201540b9802700a2471418a92570eb7002400086830f36199c9c244d3902e0cd4087808300b6015c04080550816134c9b0875b24323c2486b8f0b039e03fc27b84fb031a004401091392426)) (q (ReplayFast.packedGroup 6 0x1a84229856b046a07c43cd925b0b56232c46688c9123a241c48d890f11f2206c26391fb09fa1bd486281932262020c8b9805f024205b41a191ff24c247f433183190e5218ec35452618e2619ec32e525b813a025c205853b086e19ec8fe854724b3064c89852538a8a1082921c409264148f602c816d000a023291bc0470362442a91ac349241948ce44488fd0d4948c6017802b209548a6201844302d60ccc45345738d2215cc2215227a30a0174910c8fb011a484e46f880086d31a74038845286cf0d9c1c88368a42300fc88c481583ce2052906c1e9234d482e0f48341043647ce85386aaa3e32134404c9131011469e3448065043546960f48121067e086c0b6881f909e0cce483881e86630ccc1c48330a34705e430d858aa33b053c2fe8562a337466468983b918b946661d783a9075631aa3a8c49b0a051d2e3a886450e95464e4928859921621628c3c7230e4a3602056c5090a0202b407f51858d0e1aa28c1c2470551460633f8210a2ff155c2ec5163814a033a8b0c7130e91456e204867f0422051c0ad8027018610e28acc3ed06c144de89b915b22b24b728add137251145663c992e8a2a7222447e513d9236228422051398d0e1a2491041fd83ce00d413281fca26f44dc9708791250d44de3cd878f251d449e05280fea233029406947738e261d323b8c7710c9a1dca88ac1f1221f1a7c117510d881217c42f9843890eb246443a41498812191429b84390bfa05242b1424b850e0a3c12580d0a217029406851058346067406850f583e6092c01350ab80ba42aa879c3410435438600e865ca1bf1a54220c4030881437686e87910f1e4a5a86ed29f0f364bf286dc40300d2110a86bc2fd07491df63bf877d252543560f8869b0cb9434e10d90d1a63a1fe284cc463213142de30b8502a16b42d45898721161542d63918725169d20fe045883f216724743fd4869922621a2857c6a70432429e98e88f290cb246c4325099a132429c04548b7908e22da855c4030882022c854c8a1214f246c3fc509f84920af245fc919117d426e02284368e3319743d587190bb1426620181e91092228410d8759088539f6006883d12361f726a2c401083d10f6201843c908f246c450481983ce07f238ac7ab0e29205e200866508da107a38ac7150bb1205618a8667007207fa3f6c66508e21aa23f4c1e900ca0cfc10c87e386ee212448d88768157092405580fe8e831d143dc40d982f2186c0e940d581aa004406c47318a2604622dac5270e15130e3a087310cb912f625e85b509851f862bc87f310691eee2ff87ba8fbf1ea43dc87bb0e2619d432e470d85ca1c0a2c1c04f086515fe29a84ed0b110aae3fd81b7801a1f8c3f040838322090a005c66703f90026087805900ba015c00581b7232642b400484f3233500260058059036e01748cb80090f2e4612004c00b00b206dc02e91970d06002c02c81b700ba016c8be810d2302465c087919301060024000823122e2199c40b41b780160434087808300b2016c02b8055036e460c857917f26ee4d848d0823122e6461c3cb82ab09fa4692269c7ed10310aae8d086830cce461c20580090002211c354918b11ea1f8c41f81ff03fa0c2418a831704ca449c8d391a3009e157433d84390daa1d443a787630f4906de005805900b6015c85381b70016016402b84ed09d642da0dbc00b00b2015c0db84ed055506de0db82310016020c02c80570012000427690b3214a1a0c33386a911ea1f8c41f81fd04ca1bfc85a42aba1664d7485541b78016043402c805d00ae42a2005c10d021e020c02d805d00ae01540048001001606dc882925324420abc0f892c505564b1c34d822f06be08c493e92c923d21a143c486670d5223d43f1883f03fe0c540c6915285574b140c6915324fa4b0c9c2823123d106de005805b00ba015c15590d5036e13cc91341b78016016c02e82ab036e488c3cc9210836f002c02d805d0556134c04181b72422016c02e805721aa073c02a80ff031a44dc911801100b6017402b90d509e2139c7838f050102489411f936d242e19fc9bd853b213a0c6491482ad8aaa15642ec41b78016016c02e82ab2422002c02d805d00ae0aac86a81b701ea06340b8913724460ab491242b38c3e0792156c08300b6017402a936d270a485c9ca91b6836f06dc02a805700ba016c00582ab21aa073c07f8011004206349a7818b226e39f490b41b780160174155805b00aa015c086920b21aa03d427884e7055a0acc0e78f071e0a02041709383242e06dc9ca823e836f04a409581b68557002c086805d00ae01540f882ab21ce160c88682b10d3608bc884835f21ea443c34287890afd160e005810d00ba015c155909f21cd15fe02e8057021a439c88480830012000411890c30cce442a155c00b0106017402a81cf055615fc15780ff09e600840c6818b06be160c96d92d325061e2438645838e1a160c3ef92cb0f164a023efc7870f1249fa386c009000208c43ef92db25a647c48ac870d25051f7e3df8583a50a4b3c8ad92d7270a08c48f9457f8016043402e924324aa15fc3cd92568aff0174005810d24aa490c0c6913d1e5e3cb41558055039e0adc269808309e6139c27892590b060d6c1aa821d01fe00442bf81b700ba490c040925704864db4925867f26f614ec2aa909d0632496a2c1c4f324b2) (q (ReplayFast.packedGroup 6 0x48c2158d32f07f109f620193fa81df03bc0c6827c84ff00c491087ec84fb3ff413f91b900b647dc34491f523b21e6c898827d279d09fe13f80ef00f6102c8fa8ffd23b247dc3cd81f10d42114c24982b100ae431427e91fb06ba44c4092804f004e0ff405288fb2096237c0048801011d0d76077827f0d4201ec0f893ff238e3ff41588057218a0abc1178335081613f48fd84f709f647dc229849323ea47643cd8ee91dce0d741fe88f911f6241c46f887b10020ddc0478319001247f4825867b06ae012c26a843887fb131c8fb435d9dd23b9c29d909d06320ab48fe42b181de3ff439491f7056247fc34291f523b21e6c13ec27d10050d5e38a85d9025614e2158d1f704fe03bc03d840b0d42114c24981f123ea3ff48ec879b27fe471c1af930f055e47ec862868300ae503439440efa3ea3ff48ec91f70f3645cc02c827323fe03bc8dc868923e6225a13ec88911fa1aaa139c571277503be8fb827f00fa102c3508453092607c48fa91d90f36502447c890710f623cc48d88071ffa47d48ec940b22e601640469231000600a49e7913123ee09fc03e840b0d42114c24981f10f364ffc8e38ee91dce06c4158827306ae09f48878291055e0b6c17090c5019e03bc05481bf0dea141a1abc55d0f4d0ac603e81f1056213e427a910f0ab609f2139c2730362233443d807d08161a8422981f10ee24e1c13e83fd281d09f619a835d06ae0ddc13e8309019e00840af540f836214ec0a284250b5e009c885861f0152141c30e81e4a81b200c44488fd280d502e401888911fa47dc13f807d08161a84229849303e247d48ec879b28135014a03517f8cee47e22adc55b22fd501e8fb86a9250a198c8fc91fd24c21acc26391fa84ff3ff48ec91e900ba09fc8b994090e5109fe7fe91e900ba12448fa93ff238e4efc2b791b904fe337c157940aa7771e241a19407027b1a1409e4421880210829dac1e90435225e0f48689276909fe14891f70d0e100c7fe805d0886228448d87f91146247444b808f011a00a40029231245209fc0df80e52775502e1588504a61f0ac41af528d83d24e64151930ea2730404045435f80f207c41af910e84ff4ffc8e38ffd23ee0064946827f227150264018889115647dc48bc687088104f647e89170279501e4448803104648f2a02c6330d59500e331878f2309500634287870d554ffe1648242a7fb03d401347298e5202329c7c335271d4fee2b78442a4c707a493153f98d124c829fbc0a90bb14fd633286830d4d4fce2a69341a68222f29f8c6630f1a46129f7c68724f9454e8a98802a7db1984353539fa16602322c0c581273d4fae429863f111223c29f4c84912361fe404353e789f617629f2c40b00f6161422953e3820e021a8d2c06523494f862fc8562a7bf156c0ca450989361762282c5050b9214229eec849123621dc1bc47e386821f8c04853db9236201a482c91312094f66131866b096e1b1216bc1e905ad4f5e8d29258a7ab1ba4484c85311122422440c92d11020e129e9c1210a8a00ec09f532183d24c829e8c6170c614f3e016808ca77f15bc9df53cd90062224455843ea79700b496453bf88064efa9e4c3c906554efe34a93bf278f0cfc9a545698ed20d9a2b2c5650b7e15a29d7c069275d4bbe03492ef01214f160b6812124b14f0e3b4858ca783102421b53bfa522110a9dec0ed101222929ddd12721890b5e10c82d710cb219442453b980761514090842102da22549dbc91b10354ed619f821aa767173c2c353a18812012c9d053b185221ba29d7d2e7252202429d6c49b0a0d02460f480909197225c2a2891d119616ba362c6b10d894eae0d880d0a75304840b653a78a6217629d2c403069215cc9a59291a52222a29d1c05b01194e8626b8434a73f15f42ec539d8c321762977d2ef10a54e6e02d92c9a592437a9ccc68d08814e5e48e889721354e4e02e8440a7230174973538f87ee0de29c3c35706ba0e929c2c633215523b648e88ed0c7d244648d8910a7071fec044537da1660222139c0470362029c13980cea1e707a402d80918d2643ca047c08f000202429bdc401006210829bbc69521554dbe4138832a6db09441d250b3a166225a9aec1b902bd4d3e018909aa69707a434a821aa683248c471862aa1a707a419f90d3011d4c8614a8218a61f22a49488218a5fb0174047880325df222445590dea5cf100c348856d08854b1e0278194a27301549638ffd00e201b403791e922e644e4973846523e94b9e8fa84030ade110c45488df11f64b8e3ca86a8a58f4b1c96bc47d23e948ce9198852a58f47e4963807d00f646e496b9172a5b74a9c04652d7a3ea4764967c689067e1e6c90690a725094b1e96391e90d0e0154966c90f01194b26450891b0ff20232963d1e9005a44c48fa8687080601548ec879b230a23cc48d88a1088615bc0c69172a54f200c44488fd0d4d09f613e827307494a7e9aa88a2a523237c428528f8b92136220fd13d112909fe13f80d3094e135c8f18031083d4a3600780190cc247e4332827f23c6135c06952858cc21aa2941c6a924fb1104932c84711e51ca60168728a4c70a5c10c525b8ca61d1a84dc4010cde150c210490f9006222445584408e530634898443f880610fa37ac61703c9163e2058483213516362c685c70b1d18ee296858a810747d42058071013a) (ReplayFast.packedGroup 6 0x1072211c401084507360cd81cc8393066c0e441c78336071a10ac1e90429110e2018442843307a410c421783d2085a449c47125ad20ee449883a905f224c41748139126204a444c8e711691fbe44487ee90ff222443f48039112200a3f5c8df0fd5233e46f88ce9153237c454480b91be202a459c90b116522b648588ac9023242c408486f923221ba441c92311051f9e49187e69163248c4584711925a1c42442c92d110921c6496887091af241c48a48b9922622e217dc91d05f51f7648d87dc8e232434388463f91e218fa46ac8ef0c7d16ee46e85ba91a7235c2dd488791b216ea442c8d30b75220e46a85ba870b221c1c2486b910a0e123f3c88307090bee43582fa801b1f9c00647e58fca00323eec7dd00191fae3f5800c8fdf1fbc00648eb80c64e6246dc06926950da6205836891a3119c9c848cd83de46020fec66d03f921f603490de81b3067c06c47bb8f521eea2c1c4090b050ade03a82b6825b0684096471d8f561c720dec19d037908460f78210886710242194439881210e235bc7ad0d6d1ee63d487b88f6f1ea43db47b58f521ed2229c40b08a50c1e0fa830683a7067c0e947bd8f521ef221ac409086910c6204843090f71a749f2485380fa4d82410c40911d5206e2ff93308d5f46dc8f08689051d1566265843487fb05bc013421b8d3e086a147c471209509de35286350dd1020e1fe81910105086e3898774827b1a240f488cd0435020e8fa808322e604f402f90c500ce47a440d86a107fa01bc14784fd23f6102c229861923b247dc3cd86831dce0ff4774827723c614248fe86630d4a23e4483887b06ee0c6492c4277a3ee11c49d04083a3ee47648b9813d00ce47a440d86a107fa01bc205828f08a60d0c8ff91f50f3615f402f90c509fa47ec3418619000e00047738ee9010609dc238913123c6142442991fd0d4a151c18c88f5271a04fa041d1f723b245cc09e806723d2206c1fe806f051e0d0c8ff91f50f36017c862833526c203f40b2808318610a3e8b9813d00ce47a402f90c509fa47ec8b9813d00ce47a41fe848323c647d422a93a123b10a26144838b051d10de2e08506827b47d41fe92591dd20ff47738437027a115440d86a100de102c229861923ee11c48f1850923fa1abc8ec879b0ad645cc9d483191042237c43e83768a130114205867b0b1e10d42ac85550a111abe1fe9259086e206c1fe806f23ee0cd49b086af0d06236a357c12f11a245cc21b813d08aa206c35083fd00de102c229861923ee11c48f191d9068647fc2be8853066a4d8414880450f3607c435288f31236240c35788db8de647ea357c6e30dd2141c35785c1093649842b1843290a70ff4022840b1dce3ba432f88530a1210d2468c81b07fa10dc19a86a100de102c09e845508a647648b9834323fe15f49b0829123ee11c48f180450f3618640f88ee71dd20aec27b80f523f617640138683025a1c6c42986a511e6246c48186e90d5e1ac48bf865c90a70ff48fb865f0cc6163c2ac91fc904716ec1c291f311b5207e03281e92752207c8d3427388e209ca40dc3fd22e646e4032843723ee1a248ec813d08aa47d49eb840b10360ff209ed1f522e610dc20583fd23ee47643cd813d237207a4344833f234e214c44488d111fa1fb435491e30cbe120c2c7853b0b56206e2b5857106d247fa09ec3fd046a04f213bc19307f904f621b86a123ea45cc8ec91f70f360ff4038840b2776114c2b58277010647fc1a1813d1112208c9e240838d420ff4038840b08a647dc8ec91f50f361da49b0808323c61bcc99391fa84ef10dc35083fd00e2102c229856b23ee471c8fa91730f362cec40d91ff0d0a0d0c13b8d4b06f208741678ce2903747dc8fa879b07fa471c59d8097086e1a84038840b08a615ac8b98ee91dce206c987936090370cd410e8ce3059e0b346b68379191621dc1df891b270e206c87a811f02d94eee04e83fca74347dc3cd83fd264f1a0c8259258a61f1bcc38452d7807609ca929c021019d48c633b93a0a3f30fb4993482d905a0e148f9c8e7110d443e4448852886f0ff40c98436a15f126c26f48c983d20a5c85748a1a14e1a9a21bd1e923ee47648fa879b08ca44c4343840307fa443c8b9856f0886228448d88c90b5614ec2a3854523fa478c33d8409008a027421b510f83220ff284ec6b30cb9412e01d87ed268609ca7fec7890122233685386a8917b49f43534849836e228a403c6190b15200630e8729893614021fecffd23ee4b5c077435d91c609fe49188bc84e710043329252845f00c404640ef81de15ac8fa93ff238e3ff48fb91d90f360d74139805500b6016402b91b922e643140f886a10b0a0abc8ff822f066a062409e88891006023c0049127209509ce1fe818d23b20d74139807d047d09ce8fb91f523b21e6c1ae8ffd22e609cc8ff85390d3a0ff42058729280a47dc13f940723c51ca61ae91f71ffa47d48b9827323fe1a743cd80ef0ad64ffc8e388f311f223ec48d890711be206c42488cd1002225c2d6808d247a46e430f800524620cd4117816b03620b8437ac1bf03c914e60f8823e87fb47641ae91f51ffa47dc3cd80ef22624f3c401888911fa06542c291ff0d0a1aaa1aed1f51ffa47dc3cd80ef0ad647a424884030d0e0174221827f115222848f188df123623ec3fc86a9250a023432f91f92742)))) (q (q (ReplayFast.packedGroup 6 0x4994356481fa3da47ac89791d70f361ab447a935511264784918870a8d5f1f9419e80a30322064c35790a5212e42fc86490bb218e207c86148498ade4692357c5050d5e45b48eb912d23b646cc34a856f02422cdc48a80e50de6337a357c84900be1abc8db91bd225646ec2b78687024210fc59b88a706664ea419a891501ca1bcc48146af867e47dc8f691eb225e1e6c96791ef0d5d21268ba9171224a45dc8b4879b0d1221f4147884722de23cc918928522f11f9603884530c8219443268681241624741b4840b067a028c01f81910fca064c1b3823b1592212448981d50c3a2982489cc2d12263042424c1bf10912b260f0861714c3141c24d892381520342489cacd059202c40418c2f0a2630ac17682e305d2126c60e81e517ee2f9428383d30186091c1d585c7004e099c09688590eba0bbc77b886a909321241b389131246475489691dd23b6469c14749238f4a49848d391b89227212411d836724624f0421a84d5098a141c2e386170ac62b24072890305c2079406181b30f4a4d5c013874905fe04b2481ccc102ce337a424d17522da45dc8b4917b234e244a3f2cee9218d0cf6041833d010647fc04189230146064c918803f0322020c0388369123a482c2298367226a4cc48fe86810c82456c090805f086a131428386170fca0cfc8d293b5109e4c7419988f3109205a458f80e505c6331a424c5992406481490086610f121a923f2d1dd08ee476a20fc3030259028e051819101060cf420f90252182429486384b31dd2430c2b78d910326425c2a28d990c4b17e429fc5610b9e136a20fc0830322028c19e853f0c4a017c0c9891b22fe158442487e523d64794900904d006e47cc343841e9093042c0829043209208d481847e5867a18943f2856f166d1f960c991e1225e151459a4625a07245dc8b8916f0d0e018c01b841f23e5169e45c88988a7f020c051833d032201c41b4891d03260d9c2d3805f0c4a47949009205237614fc8ed462580be1f943128105208e4114828853f20811f9690391bd06922122312c7e523aa44b48ef91b3080219941a486248fcb18848da912b237e100433283430c4b15c49dc4621867e2c5a2d3d17722da45bc8bd91690cca0184481453f8cca240a19ed1e723ca11b490040a383221f9481290bd0106431c05190c882d71a548d240a3a14a394c0228ee92186100c033856f0d0e298422188a3114e0ccc89d85a70c4218940c99097217e048401993a90f3605ac0db833d0b56028c0e5853f107616ea2d3c5ad0b4e1e3c29d90ca9dd342940388369123a433485d83490ae20d9c6a348498ae2351a3f2cee9008a064c3f2891b22fe185c3a88435086619ec2b146ad8d5a18cc35547e583263ba485e80450322020c3f2904f0426018c201930d12ae2cdc59c91c70ade480482691330d0e0284090803310921102827c193206204149b05031a072413c8209031208a413440fc33f0ade207a9b0cb3716724d848b4856f23754d86031887d1156443c8e3856f23b6225c90051c78c5245d23f2c19322e24124897805f020a02848e381210066255c4ad87e5117214629a5c55d24853ba6038920b008a114c32084350936141c30e891d06d242f40c88ee90105469e8d391df0f0e4772930cda102ce352a774cac9020a4c3482790511dd24112564c36715922cdc58b81670eba45ea85ec083217a01c449151fb893e02ba772cee31dca17621b5c39906d542f604190bd0876248a85ec083269649848619025217a04448fd5261a4c2248c8fdc453123a1a048fd534b8106248c8ff808324c2064422983690d024d2a930c10524c14d2e11a8193226a4d2c0909331a2ea11dc8bb4ac986ce2b4c564875d23be4cc48df534b86ce47f489a9261014200cc9a55135a26a11dc899534b80c24d2c4a6916d0692477a9a5c061129a4cc619f834122f525360f4894d276a1fac428532789663512987c7dd11294c360858105208608d482052d7a686489a948d0a7244d479e23b846b23cd47be91891eea51b128c28351fba3f647fc8fe8061052a0864426880901da0284930d04f08ee413292cc06127f148a63448218a44f1994353520b8d32114a8ffd0c708ee43228fed1bb08ee46f28fdd1c908ee472a8fbc87d23eb4a4446d51f38966205a8f4c7a70e261e928f1d09910f9476633187910d59471e25384b3096a47848f78677086946e690087892409469e3c5879b240d46063ba87130f4d244e0308912a2ff171c2e78502a2e7128c013515b8476247449150cba78219ec865513181da47c410c4923924647ac2309200a1bf018c862c87d0d2a0a5484cc8ab2097443c10c491b8b7a246a7fed35b00193ba60308ee78f12244a496c6b127a9248e23b845f23d9247635084529237170428149198d2642621abd32b06ad14262418508922b019c91449138d12482a486c469244d242e0f7915a920f0edc98648c98d122322481c6891ff923f6346928c8fc7016c3f148f180d24efa0a4c01302911566204855891df1194a0148e780ae4fe246fc05b26412376204926091b301a49d24573880615ca45ac069278d1df63bd877c8017079c00547418f521d020aec5f902b906ae0cc81aa838b066c0e241cb8336072a0fdc1e703f507fe0f381fe835b06640d641af833206ba0d3c199034d06a60cc81a88837100420d441d8802) (q (ReplayFast.packedGroup 6 0x408c23992faa38f22a422051bf88c21a9a8dec4a708824a7c6a251bb80c246ca8dcc03504be20628dbc03b062a07fa8dac065067e4ed28d9c0a102060cf28bcc8bf11a545be01e845b03fe4e048c2516985fa0fb41b250ef8b7a162a853c173025930ae99090a70fd930469c488f50d4d2416296939c8fd317e48574635807a19cc3108315113e1fc40ff46218a8a108213bc19104ed142618a881521fe0dea13bd2ff18224b6403887e922464bec615926d1fb63f6413b86890d064904981929d0f36188448e861909d64bb423b810b0d5a2cec31a87a30a124b02310d2fb18224b6494e879b08aa120c96086350d5909de60892d9235e1fa4891805f25f643bc13b92410c42115424192c1244e18d647a935522dd09de2b5807122464bec615926d052a45a410c920b109a4c74981890511e61ba413b86350b3a2322877d1af21de49040c99167234a4a728b4c45522d143be04e862198224b640388621212a4bec48e82330c324a74904858b0a5a43bc11992090cce4a743cd803f22f21aa496084770866132c9764c11a35e1fa4891805f25f615bc8d9924125fe08cc3438465253a4824221879b0cce30428d9c56f00be30ac936829525fe1a542329099088545be449916ea2f31fb48b8c79b2539304693291848fd34bec3109095253a1e643f4494d8ade117c22147e9a35e1fa44a6887927124bfc6089208929b48244a6833525fe48240358c2b0cce08ec89893030d061a94877c8f52712304640a916e929b0ddc18a916e8fd302940358fdb1fb208cc94e924125fe01943448897067e1e6c427931d066623cc3f692c10cfe4e5408f816d0ade4b64241858f09ee13ec41085f9274d18868d792fb129a448c04e87e9182208cc94e924106ce4bfc310847722e24bb2608c7e9016230ac9369209051200d412f8ae121de4b0494e8045032648248b38121062a2b740fd8331108619ec9ad93c10a7604fa3f4cc2b24da04449768c11258201140c9929d22ce048401987e922e2482418a81fb10864d6c09f853b0a8e4f0433d9304a2e308cc920917922e11fa60228c2b24da094c12f82cd241208cc466924125fe0c24344879b0fd13046615926d006e43bc8d9825f241208cc608929ca367064c94e91670a8a45d490482331823490460892fea2eb19cc40c9353084143be2358459236525364a6916e9cfb0e4c145494d806646bc0908c2b24da040c050805f253a39f4904929d235e08cc920836725fe0cfc344894c9cfb00cc05881f703ce097c18a8289127e39f40fd4c2b985645d2453d0ef114d45a62419168a2db1a249c488f525c530ae97d8c2b0326459c11b92ff253a48243448815270245b2615d1b525da30ac89180610326459c97d92ff08ca1a2496c8237253a482440a883d263a086415184eb26053ff601d840102423ff49e951b5a5f611dc97f51778c324eb28b7c19322cd30ae97f8c2b258245bc236845b236545be615916f258130ae97f9177046a4904615845509064bec96c8cdf22d930ae022823724124bfc6159095006a199c94e8235248246d48b3934b031e4c148d7831700ca07fc98f8896a36b4a7497f92fb046e48248bb8815271223d48b6847708ca46ce8b892eca34f4d6c421517b8f2a0a3a8b7d16f25fd45e634a819103264a748d7884922cd45de3449175846a49028b7c235046e4824920929d0cce1a248b79167102a4e2447a87970d5145be0c792fb235e3046032833f182130ae01f917525da08d411b924124121a2461592c108da45ba615cc2b08ee4bea615c6670d124a7435388f511e623e49c48c2b220e205496c916709064d2c98290dd031e0c5c1bb833f235d45d603584f326061a0c01f8237241245d496084cb2422442c16d81d5224d45d68b7845b22e313b496c516f807a199c35388f526aa4e246a28819094e094c908516d846e4a74904879b0cce1aa28b4d2c125f6448c0308689253a1e6c608828f067e459c0c791ae9b331a246cc515b90e60d32271c05b279d137626e85c109c544d634a8069052e478a820c03b208144ce36c8704a2630aec897c69b26d50606013818101fd44b696b8912a25714dc38d812ca24b04840b4427d80ce09f2866c3e707fd432e42c886aa193220c47150c78c6a1ba2861c06311d60a649de50c185fa0caa85fc2510cb942f62e385cf0a0d42ee9a186ac916f22dc2204e53908e394a852c5cd0bae140a374c2990dd1425e2ae8438a0a31a1c3329282a09f18740e9504d89522212824c66b014200dc13180bf26be351248ac6890679037634a840300c207a4090803b036e037448a50478962205a2d3c5a70a3141062a2841ca073126c26c503189aa10e2812c5f50f693bde03288969197232c44940a3813a028a774c5f10ac1394e47992269b334a4492c4d918d5a337e4798c2b908e21f2608c6650f3604f245bc8b70a312fde33187910d51244e01b91f2914b1e5c356481f87fe0e241b047e58cde1082357c61d07de074a19ec2952261028e3f2833d0322028c85290c9218e430c343856f00ce110c42388f3159242fa051c6af0fca0cf4051803f0322020c0c98235103e018c4898bf724024724343810b0882229442388b911e6146491386a7094e479432f843497ef018c2b78b37087e042c42391cb238223cc564c79b0d59244e8ba916d22ee1a1c3cd89038882) (ReplayFast.packedGroup 6 0x1a40338ff89ff742547ff80651ff5425602c805b00ba45f2811c05b08ce1a547edc08d2152110a7ecc6732371243e2a2803b269a108227fc05727c506ee023815f033a06ec2ec42a18226023a13bc6950431049e8dc810d107d047e150811f04ee408c093805d22d9049e150811f22da4bfc3438277204611a4487802900624b04016916700564254220827720464bfc2348687115223ec8d792090cfe4bfc150811f04ee3f6c7ec929d17ee4c14194821104f2090403a80a5081207bc0138127028a4e3426a84c509fe1762487c27720464bfc2348687121e47c2898c075226147c613b808d204521ae333802f0ff61fe49c4931d001607fc91483b1048e21aa8d7c27720464bfc8d792d908d21a1c02e802f25994756017810d107e4e428d7c2a109fa047a004c009011921ae344805b24524ed417883db05522184435516d89fa4b6289cc02d279e42cc1395123839e062a3f2c5490fc9225e344879b0fd90a8694e916d04ee408c891805705424b0401891d501161fe498e9139248247c48d7889725fd47c60c693a4a3ab4bec891827720460424976916d274a44e4920811f031a4a748d788f123e145b68ea82a1a2da4bea14dc667005e1a2402b87fb0ff24e2498e800b03fe239c91493b505e20ec414d82a124db220442a826ca2db4bfc9dc934b212a4e9489c924104ee408c891847d27764e74083810924da4bb40d884cb01aa094c13c9209005e45b4005539da7724e729ddd34b212a4e94027912304ee408c32f86670cc648249828329042209e49368107011d4ee689c924104ee408c89180570ff24c7497f868927714d2e9d2804f22724904891827720464bfc34493bb26964c1433192fb08fa1e3c27d91530d514eee89c924104ee408c97f86892246115427d87f9263a015c9dcd3b5253a44e492093a5067e06348d753ab89d6137a9d4c02d08e618829d2d16704ee408c94e802d2246015c9d292ed0212021c90988fb04ee408c97f847b11494e9e18a81faa74b459c08f86fd24da4e9497f53278cfe4c9a9d2d139248209dc811802d2246015c08393e924b14e8690980868e2f1c5c183535d808e4d729c3c8c50ae94d860258432a27309dc8119123227249b408392ff270e4b64234929d25f64d849cec277011e408a9c8c66723714e3633f805108714e1e08f84eb0e154d863cd935fa4264d0e47d86aca6071a1c234802f22e3199c8635139a5fe047c8918277204644e48b8847b08d24bb48f8c4eb25b145c613b902300ae08c4904802f011944e608f82772046448c02b913925b245c423d84eb25d945c694e921311f6229289cc7f9108e09dc8118469122d1aae3338683182246e227dc02b00ae44e208fd2fb023e484c47d84fb26064bfc34191710d55047e27d811f212a09dc81191f10013002404751f189f609dc811811f212a00ac97f93030116043c08092ed224647c447984c70f2a4bea993c051278147c642384fb26064bfc34184ed08824b628d3c02b0d06043c863d2a7011522de9a18d4489f709dc81184fb25fd047e97f82772046047c27dc47d25f506068d381fe823f09dc08f929d048609dc81184fb00ae448c052805b248207c402c91af00aa4bfc08f92090cce22dc96c840b26061a0c15788530302012c02392c122ce489c9c091b689f74bfc08f92090cce13ec981868304ee4b6c81144f7894e351208fc4fb04ee408c08f912300ae023408f912326064bfc34187f9242647c49c588fb24da431c353411f809222dc96c840b03de01dc0528027023e4c9c8b384fb04ee408c7ed8fd909da13dc9af926d04f244648b181a50c02136493188cd02560c248d78059011a04ec9ad87fea6bf13b41648704a64f09dc8118049116e4b6420581ef26be448c03b80a5004e04948d7805909f64c9c04587fd1172049c45b92d91fb63f64276926325da06ec28c84a722154c9e024932709da4bb29afc04909f64d849af926ca6c309dc811805726064bfc3418299020e022c3fe921310d223ec16a92270d4e094c9608663119a0ca4982535f84ee408c02b84fb011a47c613b902300ae4bfc98187f9263a08c49209031854648a227dc8b725b24bfc981827720463f6c7ec80010052000c0178031005a482496091670cfe4c34976932709f6448c818823124820a8c07691f1245140c69818277204649b414c80ed10121ff404744fb8cfe029403b9395024e13dc27d92630ab640c2998c90b019d4c9e13b90230212044c891926d036209e48b1530d89024a42971c6830d4e4a7e47d9213011d22de13b902300ba4c0c97f8683116e012c9608665117922de13b902300ba4c0c45b912311d622ac454880311f6023421d850525fe09dc811802f006200b490492c122ce19fc26584390aba4bec4779304916f029413b902300ba4c0c97f8683253e00bc018802d24124b048b381b12756458c25384cb04f24bb49368113116d4a7e13b929f20454b3e34188bca53f4c0c346805d259944f689e883ca523012c2ac52839166221a931c4f727cd49863479262a40f146445c87fca4070c5c90152058ce635128ebc68f005604048eb52038ce207fa8ffc45d088147f6401808ca3e719cc99351ef82aa0cba8f3c49d0d6d477e17e8364a1ff43fc1bb51a7a34e04fa8eec54522e9476e347805b0212475e151808b21a208628ead2c104ee))) (q (ReplayFast.packedGroup 6 0x4e540148207238e24046f781a303424e547b8868325b64fb48a98008a5b711f47b6490184c6067425b866b27b22dec6308901113a351421181391bb211d474f51c78086068c0d09395005238a46e8866b1c7a11d4341943f27da38cc47a9355208d27061c6839f0516175c0d085c5034627048e381ef03ee4e54a25802709c24b9ca2f826325b6511471e545f881617142eb84e1073e06741ca8e411fa63dd47c8945f057e3c5414b8a0b017a2642a2fc68d006e08cc7018fc5021a1174a24c05d0116454c91352e7871a0e7c14591c7034606840f780270b8a175c9ca84e1033a515c4c59467071a0e7c14585c50bae068c0d091c7272a13840f78027289607dc4e0839525b60afca3151c793820e341cf828b03420e540d191c728be510ca2b9465057e07c4013944925ce38f2a24c19d2891519ea238e40a8cb510ca31d4412756175c0d085cd034651540f880270816142aa21d46328863902a2fd1c713820e341cf828b0bae06841ca85c503461384204802703e20afc9d594552882518ca2f8e40a8c7097c1318ef0a8ab515414c82951e3151562eb85cd0b8a174c72b82971cf54eae0d1819f01fd471e4e0838d073e0a2c2eb81a1072a17140d1819f1e7a38847a08edb28aa09942708409004e07c415f8efb28820a8c07f8e5c93830e341cf828b0bae06842e281a3238e3cf4710944b1db60994a2a84df09c2102401381f10c923bec9d581fd1e5a20f434a8069263a08640cf89c109e63974072893ca8ab3b6c13281a10346515c25a84b71e623ca4204802703e2192421a84870479512e7108f3d071a0e7c14585d7034206742e281a303de4e5401384e11e5212dc4f889ab016e258a8e3c38d073e0a2c2eb81a1072a17140d1944b238e517415e945503de4e5401384e10816518c70d8e111c5238b403090c508b638f2a31c26328c65102a2ac395071a0e7c145944b28ba0af48e385d7034217140d1945f04c65154a20802708121384a31d457096e518678082951cc9517e70d8e111c320a541309440a8ab0e341cf828b238e098ca2f851f033a098c4c3945528ad517e1c6839f0516471ca2e944b0c92175c2e685c509be140ca2b93ab289951760d1819f28b71bcc07f5459a1a2022aa2bc1a1034627b44f88026a89b513425a84b11c51513671984b71ecd471e1c6839f051606840d191c7004e39040f78ef104be06744c3944d13da515605c893ca89b39040f78ef104be175c2e284df09e624f40818e78a757175c2e2944d275610d2a26c4830479471e1c6839f0516512c7e28f1508163e44034869508123dd422d91c700d21a540d1819f10a2496410c8e79052203faa25c5d7034217140d181f1004e102420584e1289a39047ba8f91006e512c77882331c063f14086945388ea514634390aaa897067412f944aa89b17142eb840909c2102c96d82610cda27c4a268e291c5a00f471e868708b6513e608800aa89b0674130898b017209844a052db881610240ce92db04c6512e4f894499316511e05c8940a5b738a47168e190cd608cc6e88e3d006211d402e868725b54b9e1c6839f051639047108e430e0a4b9ca22ce431c8219841c6839f051638840d083950346386c15f82972882098470c81ef272a009c714840b1c5a01a422d88c8a88306840d189dd13b6009a973c6830cc206840d181f1004e10242058e291c5a116c35388f3108e5104973944384c23862a20c1a303424e54714868303e250fc013840b1c5a116c11993931ba150fe0d181a1272a38a401480431ba211d435388fb242650f604684ff00ba38442768e2ca5cf102c716845b0a4627aa3a0c5fb07921d02453c56d114e4b9aa1dc0bd035950e610e8240a86f05540ca54358b3e168459d46c98d921b4432e54338cee19d42af54318c361da40c4858aa85f0f3c301941926ae1caca1341878306061c013542d8c1606642f18882a8570ca41625429849e0b0aa13c6cf0d8e1972a12c7330e861972326c64d0c821d32a11c6d509c123a62f194209027046440988e88b93112c244437f819206f2138c5cf0b92162a135c27106fe09aaa0ec2e328394eb628f93aca8430edc05b81aca83f17f439b9418a83b0874160541b8c82192c3708704a8330f3c3dc53f98c064fe2a0ac3ab05965052329c6530e9d0b1633e821085830b141c982c0a82f18640b9858aa82b091c1364d198daa1362680d4151a320dc4680541586e60db46a55413829e1582a08c7270641503e29a812ca81b0f0c9ab540b8b7e162a989c61307ca1d749895409894602ba12ac25506394c4e0b387c526260732a03c83910c5501610e82bea80719f433c87bca7ff10ec28553fb8d8217ac3d853f9879e4d5a18fc38304aa0c7a9f4c21f004d4f9e2288504a7cb1ce43dc53e3845245629ebc6d30d9619729dcc3cd27714f1e2e484dea78b12a42a553bf8cee4f029dec1550ac54eee43a8834a77317d496c53a58cf610d29cec5310259230641788c0a69b0534197534b84020cb2982c52d0b114bfe226865ca5f701d401352ed8126090a96cc6d726ad4b0643082a6a53b1c543a6524187260a1a904c8bf0a9547c61f482c2a35f0bc4440517d862209ba854d0a9097545b61d885e5017a459e09c81aea15322cc41550959112249a7ffc21d05791cc605d80e5059a072c3988ffb902220da7fcd0951ff6) (q (ReplayFast.packedGroup 6 0x6840f7840b004e067428f8aad15ee080c96dc0bd15b54a9e0d181a1272a3a5e23a92da9c173ee49fa8f6c8d57243c9538e0b287a38e43558e970485512e7b193031dc13a5e01594430342068c9ca8e97289351447b14e9780563a5c7c2868728913a5e0158e968d574a9c4878e0b287a38e401581a103463e843558eeb272a3db474bce9712251aae8ea86ab00ae3ee427e8e70a88b1f7c3a5544382260434719543da54e382c48780bf0df250f4a21530380ba4c0aa21c1a1034638e47dc8f890056043434186ab00ba3bac045939524263db447d9226a87b02fc37c890f254e382c0d081a31c723ee434186ab1dd64e547b6922711f6484c27d84ed1ce14a9e7058dfaa093175c2e685009c17243c0d081a31c1641246e88def272a37849c8938911ea1e5435650498f2a41249538e28a7b313ac7b15049921e06840d19395254e386401786ad11f6484c82452a7a6be00260158008a09350f47a3c08f0012044c7194e0b921e1e5433281a1033a4124354828f11ea23ec9aa938924263d1c6e88dd9006e3f64210909b1bc214ec705804d213b0ca40af5049a09223d435650498d121a1c0d081a326aa4e2444986ad11f6484c7a38dd11be6378c6ec8fd903e23784026840b004d3d1e018808f0012044ca1e8e329e871acc86a490f817e388479c8f351e4a1e6c4878de7005611f400487fb24264d549c488fb1e8610242058f291e5a1a1c3f64f438f36412479486652136225c3f692a71e863bec34086831e8e19d438981f1213a3d02824c1a103464e548248edb004e199c0f886a90d123bea487c90f274307bc0f8823a921f3ce479a8f25017e4e849ec879b0342068c013840908163ca47968665032606447448eb50ade243a9ecc045008601047948edb0c6a3a229d0c47127424f62a1fc4090816123a531c56f14c54f6622a847108ee3ca479886771d354e860228f28a54f1a143c386a8a18f19943338f2900a23b6a824c051009e3b6c40a8e889d37132421a49c18e6e1ee2480c64b0dc102fe4e080bf1e7a38844808f29008a379c0288edb00523cd474d846708f23cb479884ed1cba015c08093a09d3701146f380511db600a4a2581fc920302fc7108f3d138200a4335890104ca3b6c021804d1bce3a2479a847327523a5e44f8803001124062e285d70822138405f8e211e7a12dc4e0838d073e0a2c480804d1d1210442e285d327b23cd2480c5c50bae104427080bf1c423cf425b89c100520e341cf828b1202379c76d84b70cd607f4422889d1a8a11cc79a49019db601047448901062a3c92480c38d0736510a402c4591f6910ae2768e78817f02fc4e0842b012e380a215c0bf138210ac7ba8e41005204347e284751202514c7c884fd1fa61a0c8968804920302fc4e0842b1eea00a472089011de201347e284751d4639e402b91391f693a4e2398fb492033f644229213001213fc22e846f120110ae720802900a201147788e0308563ed400484ff08ce11e4480ce791f2220162768fa8885739043fd938927223f1205fc9c1071a0e7c1458901218e02fc04d85d30b8a011402085610bae138402192a704c610ac25b8c85191e201474d946708d63a4c2758e96900b06745bd838d0736518a215c04504c651147b6842b1ece51340888ae2885713ac7b18f710cda1a1c2329048817f270448090c7254e37eca3284eb1be602fc25b94450cda07f49c488f51bfe1a1c23286a6817f431c48089c1071a0e7c14592a728ca10ac2758df31bf6098c0149467288a07f44208805287e028408180bea8cf175c2e2841108b21384642442b9382240486392a728ca175c2e29467082212dc270842aa8cf1154a228def0cda12046ff8df30d0e412660881fc885711544e08901218e0e341cf828b254e519413184f31baa040c824842aa8cb37ec131838d073e0a2c2eb85cd0b8a137c6fb84b50c6218a4649442b833a2dec1c6839b288a37bc0fb804f1bb210ac64794638272510e1958c60a87f13cc6ea52a78052374402280431c52510c70c92a71c794f662b08545191d4a9e335800b108a4e2444e88f5208e38cc2758e2d08b61a1c35350c792024a9c8638e2d138200a40d081a309d638cc08993d9272a38a4a26866b08de169c6a253d9a54e431c7168901138200a470c866d28ca211490984fd27b1431e95389011382431c708943f08ce38e2a1fc029020e017404587fb26aa4e24a1f8e190cda5192a1fc1a103464e54026943ea18f00a4a3190c71c795196a2188191c31518e08984f31c654a9e48089c1005204343859463254e431c2798e74a18f017433084690d0e431a953c05d021a00a495394651ee2014477793a183fa4e844225465821a117482452a78cc211a434392a709f5518e01484eb1f1a518c3fd84f309fe39a2a31c6610bae06842e685c50ba6068c9aa938903fa3b949ca8f6328bf12dc23a8d44a89721149098008a6fb4df46a25049896e4122433d38910cd5116a228051008a3782a22cdef00863b82a1fce291c2619ac9d48e38a5cf13b47d5490192024b9c1215153a2a6022a9ecc4ff1c214b9e04b89c0a38f0a6408182d4920327041c6839f0516175c0d0819d0b8a174c0d19395009a13844808f791c863a9c25b826316f6081c63081390ac2323a480c5c50bae068c0d0939509c227041c6839f0516013402181a30342) (ReplayFast.packedGroup 6 0x22a46378d5108860a2c22c84c91bdd05ae059808900da01bc038806b101613fc487856f032626440818e611cae05ac72549919c4a386c0b58e12921f38b40818e689017385c0818e4e89ff38e40818e70816702241cf85cd072a174c71080b31cba04046f3806d00de01c475a82bd1e5a3cd42c4856f1df63ad41ca839b033e3c941b0833f182a039466240b380d601dc03a80731bce3cb477d8eb500563cd404dc56f20450226044809d0166147c04d40b38112025c059428589fe0a1422d84711f1113fe7b18f7108ca3db2142cadb1f1902ce68a81a303422824013840b017e022404d8c11121e0e341ca82850df2202c11983ff132213fc059825f1dde3b7c22d89a587ee28da4c8c19d1316511ca2b480b873e06741ca82bf275651544c89441017a282a142cd15034606845048027081602fc044809b1822243c2eb839f071a17341ca8253050a08cc71489a51ec63c0434380691016304478084f323663992714c40b1e223e3434a80691c5213cc8d98e749c53102c2eb839f0b9a0e5440549a588160e7c1ca89a5057e4eaca2a8a0708b63c147348f9524b221948e349a5881613cc4d2845b1e0a39a470cc689237526960d0819d0346269452f80b912b134560d181a11412009c20580bf0112026c7168c111c521be4721868d1c7a116c33286a711e6211c71c827d0322385a504c0bf0112026c608890f073e0e340ce839503de07c414286f9057e4eaca2a9441140a263450484ff017a38f42388e38982319dc02284871d352b6e22c8fb090170afc9d5850a8137202c7d28089013607c45dd880b1ece1994719890f0342068c119808323724e2447a8097004e102c7c2845b0d0e489a405c089013607c45dd890f0342068c405823315b6102c04b802695b72b6c7b88eef1f1a12cc01b825f0ce6206422b93531a892b6e2eb85cd0b8a174c56d8c11122644b444f86870fe24e447724c119ec63b8434393910cce304256dc46108da3d8a405c089013607c45dd8e29046638f47128e19012e00f4332846d034206740d18027081638b434391bf11ea4d549c4842103fe205429d830902be384a404c40b0a0113fe68a8e2881db05fc3b4836481370e7c1ca81a3033e026c07682bf01fd03b6a2e809a8167175c2e685c50ba638b412f8ee481370e341cf8809050a13fc044890f1eaa026c059825f01da4e44422889d1016244ca30480b822224f45dd40ed9cea0a5478840b39db20a5472a409b89fe243c7aa8111072a0e7c15e838d10120a140ce809b13b6263412f80b31db2395403080ed1016214476c92591ddd026e27f890f1eaa04441ca839f057a0e34404828501122eec04d8adb04be3b842368eee977706840d18409008a009a04dc4ff121e3d54088839f1e8e0e3440482850112175c0d0819d0b8a068c26d8bbb004e026c5994f559e8e13fc044890f0342068c7168e1b1c22102c8248027008a38a47aa8d991c79412627f8395073e0af44878e1b1c22042c14a89429eab38a42368e3c9e8f175c2e6843b0a0610eca2e904896672ccc55a80bd15c1345612f8ee0901302242eb81a10b9a068c0f78043004e102c2818089034606840f78043004e102c2eb85cd033e20225ddc40b121e38b47b181110966258a355c1ef0086009a27fc4ff1f0a38cc4878a591cda040c3554a59873e0e540d1819f01fe13f415f44ff9c66243c2eb85cd0346067c21d84ff020639b4404c0ff0de6140227fc1a3033e13fca2d86ab9e1238cc044890f073e06841c6839503460af47368295128a250c0138043050a020c12f8ada89ff10ec824412781161fec9aa93851a89022648784ff0d5620242eb81a1033a17140d18e3d1bfe3e947c6802b2886118c201805d1e8e022412f8eef03de4e5426d848d1ee22eec52c8a5f0166009c0268e9f27064d540db81330839022671e8dff1f4a3e34a218f4700ba118c01585d7034206742e281a3024e3bbc0f7939509b612347b88bbb190a297c013804d041a3a7c68a8139011242cc20e412780ba118c01581269e8f0174231802b0342068c2598f71272a3bbc093d385024d202627f86ab121e06840d1840b101207c401380291c7a37fc7d29207272a013c7778e9f04be518c7a387fb27124e9c7aa546388f23ec2903c90f0d5613fc6ff88091ee2068c0d0840b03e2009c0148e3d1f4a12cc2379443240d50f6395871ca54f36e43e78d74a40f481c7a348df81164344930480989fe1aac48781a1034638f46ff8fa51e2220247b89395047920264048fc900b6043401584b308de022c3fd87f926aa4c746a2863311be4a9a404c05b021a00ac0d081a3052e4984426885110d2484c16a808b04be11bc77793951ee11ff62768e7489ff243c3558dff28c650f42768e3d1cea02847e4829900ae043401580ed10121ff427f54638d563e343558dff287a3f24346890f1c7a04340158fb108ce42aaa29c5d70b9a142aa26d31f043150f637c80bea54f13f473a4eeb809a50aa355c0bf1dd61be43554eeb9dd61aae35592a71bee11dc6fd52a788fa11ec7d04eeb8d56243c953943d08fa11a471c8f891f7213b47758e7104be4e4443391c6a87b4a9c355890f1ba2381c6f0825f2722210443491c71baa13b46f984651bf54a9e355890f073e06841ca81a3272a4a9c6e88e071bde116c6f984ed1baa0b0c08182990346))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2414d8fa909da3e440348a0908ca3ed201ac2731c82068c0d093951de23f1414d8fa9033a01140278e031d4621ac2178ba71f2213b473c85a700ae0404050803503ce13ec4ad8a62974f3f141398e41006a079c05f819d08061a1c234805d141239e4050810109f6298e55a8b350ff604cc0db4a098346067c504486b834606849ca8fc5008a380c1cf8273071a0a3405f8e41033a067c4358f910d0e11a402e8b33020239e4504c0ff05220abc22090991e2921ae0228e03073e09cc1c681a303424e541468e411f8a0a6c7d4819d09da39e40808b330b4f11f47da42739f8a0a6c7d48a051eea169c7c884eb1fa621ac014803f008e380c7518475141209cc7da4a098d060a6c7d48a0525ae3dd2435cfc505363ea42d38f9109d63f4c341840b140a3dd433281a1033a068c0678dd1004e13b41298f1503de39e47788061054600f450445a79f8a0a6c7d48a051eea19940ce81a310d6298c2d384a7174e033c12982791de200f4902889f0fe220625d3ca6305363ea45028f750cca00a401f8d451c06227c02e91fc8b4f1a1c14d8fa9140a3dd4332819d0346034406a8029007e01241298e031de2017440c85a7107928160258a0494c70a6c7d4846908b6380c7ba803f140b132c882486b9f8a0a6c7d489c709963dd422d829b1f52271c2658f75094e10ec7e2839f071a06742e685d3034621ac701803f019e3ed40c882871d961624531863c90d71994343803110d635124e3c39f071a06740d180d101aa0124143486b80ba22542d3c84723fd0ad670184671f690a6e2eb85cd0a1a0ad4281829b1f8a11dc7da429b834606842d38e41182a012c204829b00e2009c24182b51cf221ac286839f071a067c4e3891312b20a1c07282db14090a6e7018ba7182a10242d38e41009634546e88f151c060ad473c8057021221ac778802f032e022c14d8fc49ba306840d181f100fa009a68ac2b50b9a175c2868502982b14342e285d709b23dd415a8e7910d63bc42d38e4112264414129803f1c0604242378057107f19cc01e883f10310ad660a82b49413513440c42b594123cf428682b500ea3c547c8850d14123cf415a806b1c0621ac778802f00e63b2c637c09b1f690ad62eb85cd0346067c07f82b50a0130562d38e410a1a282479e89130346067c03b82df01fd282643585a71c8214341cf838d05920a1c489c5d7033a17140d180d5019e012c26c486b8b4e390428685d7034217140d1804910d6305428685d70b9a140c2d38e41009206740d189131e7a09e4067491380d6380c4898f15182a3e44504811325f9305603d807700e2380c02a8e7902123b2c50489131e2a3f1434490d31eb1282660a8a0900e23e4422f8fb49413169c720804903de06840d19395004e102c7ba84571f21244e28685d70b9a244c03a8c6e9227169c72081a3009214342e285d7034221ae9ca84d92209169e05885a71cf221ac68a89131e2a01d411880be92273f145048e03021e00ac02d808b0ff64d5443585a71cf214342eb85c50162137c0d081a312263dd49ca882100ee1242435ca091c0600ac08785a7032e3bc47e2847b0cce374478a805b234e022c8ea886a9ba3169c73c80b10346067c03a80bf055e03fa68aca09182b2e9c7014a098b4e39e428685d70b8a02c426f85cd00d6282405f82b5055e3f4c78a8501182a3dd47e2868f0d5711b4896463d8342068c35545a78c7a380c06d850d0bae171405884df073e06841c685cd0346140c2058071182a3dd425985a71a2a374401380430519169e28685d70b8a02c426f863d1c06173406d8503182a3dd4259810508aa3f142d389129ba314342eb85c50162137c31e8e030b9a036c2818c151eea04140ce8fc508da2cca68aca5b08da3f1260ac071008a2eec2418649086918f606d850d0bae02c42e6863d182a0224637c07d0a0530567ac863d005606840ce8ba7046213ec7788fc50ff6199c9aa938903fe47cc901881506123dd47ea8ea3009e15740af463d974e13ec8688f150c7a3b2c60a920d1f89305619f8f588c7b3c5402b8ba709f61fe460a931d276a0cd431e4c158d123f125d3c4791f6918f63fc884700ae06840cf887d1f2201ec0c58585023e02447ac40eb83d24f6c98e8219042a03ac31e81630fb92b6e23d868922e1282e30981ca9413068c0cf806b01fd264648a8b2d0f9e2d5a48ac7d10f9a2cba487cf951d9e3c6404d8fb891e33ce42348f2c90cf22341fc480ba60e2afa27fc19d033e079219ec86705a905ae044816b1baa01d4120416b811205ac6f98de700fa378c6e880a10166015448a8dfe82d737ec21d80db0bae1734281808902d6378c03c8ddd0ade17342e9843b0b1237446f380b3073e0e3419e82991c0e1be427f433d811205ac6f180791bba17342e9843b0b12036c1cf8395067a0b0c37c856f1ba2379c059839f071a13fe1458e0304c62b9a19ec08900f237742b785cd0ba610ec2c480b315f505ae0448de70d2a374405080b300aa0cf2059c0b302d613fc08181071ba113fe0b5808909fe3744708807700ea01cc7168e1b1c2e389471c846711e113fe0b580b3021a37540b580b3021a37ec059810d02d6022403b8df300ea01cc2e685d30b1202cc086816b1bba15bc6f18695022237dc0448055073e0e340ce8395073637ac1b0833f116a2e9c42880b70172) (ReplayFast.packedGroup 6 0x704861829b00ea009c204944b1d1e0a0ca1581811ef907062eb819d0b9a17142e981a31dca07047b142af833a068c7bc81c11de50a6e0ce81a31cca070472a419781ba00cc0ce81a3032e070e0148031005e3ca476d81c189ae0a0c06b41818cc64b3a06ec0890166015406e818100ea01cc0e081c305360abc70d8f051d6200ac343808b0ff2211c13e8f0c855f02240c08075038203740e1829b00e601540598689055e00ac15a8e16855f1a2404480550166022c3fc931d24520abc14b90ab1e590abe044807500e6243a14dc08900aa02cc79c8e3d1e223f2401588de838300cc3598089030201cc03a80dd00aa02cc0e0829b0112060403a801d003e0204019865d0cf208f20e0c0330df21a5c0e08f8d1c5a3c1475e8f851f3a00ac23d945924690706157802b072a07047888ec711b23f3a1cac46901161fe4909884711f61ab41ca8eb11d82246476a43958d0215cc13e8fc0855f38f470b8e1b1c8e11a446c429b80661be4044818100e601d406e805501660abc14d802b1c7a385c70d84690d0e0ad68698e24853702cc044805501ba060403a807300661be4157829b03824ddc78842af9f1a38b47828ebd1f0a00ac23d808b0ff2484c98e88fb246a1ab47ce878d0e263e6214dc68708d202cc85542738cca35120e1c1c11f1a11f47c441c188d2119c7d8418181ba0604a29419791e23cb479c8f410d0642aa0c0c0dd214a03ae37c803281bb022403e80b581020902050cf111e324fd4780408589021324410406b82c2065201ac4d1220900ce019829b1f52021470184851f223f147da80351eea01ac778867308aa02849aa88f5230a1e6c7ac40a180660a6c7d480851c0612147c88fc51f6a00d47ba806b1de219cc01e84550342067421086210a763a8c020815f06123d643cd916e810b00cc0408085006a3dd40358ef1007a00cc22a80a1011a028406e8ea300d63bc414d8fa900663f147da80351eea19cc01e81e7080211541d185d70342065c0ce85cd0ba6067c3fd9355271210846a281ff001614ec2f2853d06120ec40dd8e4104b202ec25680bd016a06dc17984ed1cf22aa4075818d1d9503ae0e081c31045028614d80a11f51037614d8fa900663f147da80351eea115489c80a180ae10aa035c0351eea00cc22a806b008601347018ea31f6a3f1444980a1017f227c401808e814301ac0218e03001e012405f8e41006a3dd408082af1cf1021601a848e80d701ac7e2407f8f16229a035c03300d60274701406b806a3dd433281ef006611540d0819d034600c40358f910816009c7da805522723a8c04687fb26aa10849a7853b213a3f52035c035010200cc21d848e806b0a6c7d48035140a390201ac29b1f5200cc2438e03005612047c8805d1f8a1a1c22a92cc806700d413980331cf201dc03582b480db19c418d8180806709cc01a80331d9601b403d82b4806703747ba8035001e0a6c7d4807f0066380c017802b1de2390433f8558806701fc1ca827301ba3dd414d8fa9010a28147018e41006618d203fc27301ba3dd401a829b1f5201fc5028e410202380c0388f911f6a11947e2407f806a024c14d8fa901ba3dd45028e410142058406d84fb1e2a00d402a8e0300fe0e6c3fc85a701d50e6e01a8055010d0e5601a807109f63e440b08f150b9a0e541cd85d31f6a16247ac83610ade0cfc58e45a78546169a27dc273006a01f403782b5856a3e42139c0350c7a01f47c8840300f23b2c03a8e7904e6380c06e8f7500aa0a6c7d4819f140a3904015810109f6028456689570ff6088c0db8163162d18f61398e0301ba3dd401a829b1f523c5431e8e7900ee01cc5028f911d9639040158c6e8c7b3c541398e0301ba3dd401a829b1f5218f4765807b1f221a545028e4100560404855463d81b63c54139803502c201fc1398e0301ba3dd401a805505363ea45028e4123ae169e2758fd284e7067c01a80550b9a174c035806f00e201b473c8f151f223b2c7da85890d2a15bc13e8c2d166e22ac072904a81bb09cc01a85cd0ba6169c701806b00de01c40368e791e2a3e447658fb50b121a542b7827d166e228c06e863583263a8a2d3c0350b4e3c54018827300aa02343fc88471f6a00d403c8ecb00fa3e4413e86871f89169e0188273006a01547da8f59011a484c47d88971f8909ce1398e931c0509ce01a8071100a3e4201acfc5006a3dd413984711f6909ce1398e411f8a02fc01a8f750b4e0abc73c80a10cca00dc20085c50bae13841cf838d033a18d4701810116662ad44ab828d009a08347518b07027204c42108057261d18d62d380351eea17142eb827309c239041cf838d033a174c02080431f6a1584751828d0a8a2ef46c780bd190d0abe14d8fa90346067c15745a7806a3dd413980bf1f8a0a6c7d481a3033e169c157c4ed01fe3e44157868708b63c540348a088b4f00d47ba82731c823f1414d8fa9073e06841c681a31cf2169c22d84751f22380c20584eb004e18f4146886a8b4f00d47ba8273017e39040d081a312b20404701823703263ed47ac8ef10c6a3a8a01ac2731c823f1414d8fa9073e06841c6819d034610249ca828d006a009c2d38fb510d613ac7c8846512b2268405b89e890d739e40f88f15073e06741ca8fd3058e0a8c4a1898d016e276a2d3c273017e00d47e281a30342102401381f11e2a)) (q (ReplayFast.packedGroup 6 0x379c0198de300c201546f98dff08ca431202acde302d6379c15a84eb1bde381c6ff866508e2232201ac003011205ac01980b5001e00d40018089016a01dc6f98dfb00e6377403a8de30d2a01546fb894d1156443c45a8dea816b000c0448dfb02d6067c8938291030237dc05a8de314b237cc22f808a816b060405a80dc8303000c0448dfb02d600cc0ce84d1006a13b450280d50052011c0248df31bde094c6ec8de108b2477206ec089000637ec0b585d7033a17346fb850108163744014804b008e01246f78dd91bc211ac2a2867322ea1084129889901aa22e425386290a2d022606e809301110376019818101b9070e0c8858a832f05ac02482428303003c01f8088811701a4045412780d223f2077c03d0ce6206206ec19d0346033c36c80d0816b068c0cf82bb00ea03fa050c01f21c1022e34a91e2801719cc8db400380660374001845524623a5c00180dd006611549188f7108e63ec2001c0b50006037479c800b1ee2022c2058dd1008e012474f8eef0ce602840478fb10ff64d549d440a18226041c3fe8fa48117002c7b88031006606740d18f8d00ba022c77782830092035c05084a7024d022e02e800b1ee200c4019819d0ce603bc0238e9f0116044c0838fa51cea134427980d51f92094c346913d1031022e339805d0062022c3fd93550c423ec2077c00b1ee219cc0188033033a068c050808b107e1fec129935509ee035a050c113006a3e92005c0330096135c88240038102000c205800b01de000c06e81970142070c205843b1ba2012c9ec8f668143037400180ef032e102c0508dd1009601247b38f290856041c2768e648143037400180ef032e060401981a1034602849ca82b501063eac7988f090cce121a050cf0114b2016c7948e65020e028404542b58cee4c32050cf2928aa02820c0c0330302003c882419781de000c06e80330736065c007805500ee00d479882b51e11065e1cd80ef0006065c0e1c4eb1e12016c0e184eb09fa0ad6736810728b2239a0cbc39b0cca1044077800301ba065c77d8f3100b612b402382b51d1112b601a8032832f2964a2a819700ae0284083808a81431fe4909931d11f648a405041979cae065c243c05b11910e6e001840b01ba374402482af8102090a0e1c4eb1e61065e2eb85cd0b8a174c9738e7a81df000c06e80ef032e012c0238049055e070c1cd84fd08564a7c9fa8ea7017e224c705442b9dc2199c9718f788737012c0e18049008e102c019839b1dc23a3c732866700ae022c3fd9213271223ec0ff86a706361a143418f7d1f02121c7bc439b8096070c0248047002a02fc215929f27121994210853b0066489c35686850eee0e6c7418ead03fe0c243928eab0cea1dca1cdc6ad0eee489c34293f527121994210853b0d42102c01987e5112612b40ff830900660e342e28fbd1c160e6c7e044ad9de63be477a84878d661c4c33a90d487371acca2242b5a2723cd20e1c033033a044c0848f291cba13f47a08683244e23d49aa93890736070c06a42af832e003c00182af0226042452c8e5c855f023c06e81970092011c025801501de000c90988fb055e0ad402d8ada856b484c47d87fb26aa102c0198f0101423a1435986990fca489c78e86850cea3c84389865c855f3b8476c829b8cca070634486a6832f03bc001840b01ba00cc0d081a31ba2065c25384d703820abc15a808b0ff61fe49aa931d0736205c7708f0103de239c013807705350ad60d081a300aa016c01381ef1db10abe001840b1ba202040fb823c838300cc0ce81a30226033c0e193530735065e88280dc81df000c2058081001700a46e882408007037404080330006065c0058001005200c4017802d03821a1c077850d02260abc26b944b1d1e0a0ca158f7d1e9649f45fb42af833a068c06b828309923b82077c2af0065002e0408033033a068c243800b01a200d406784ad04a60a0c44f82b501dd12b625382730301002e243811300161fec04580550959002e08980330bae06742e685c50ba6068c9aa938909f6512440b84a701ae094c141800b28a23b9227dc50d010200cc264c4912461121e019800f0096012427d8487094e13249aa82731ec606047708113260513ee024800f0102175c2e685c50ba6094c264938900163b94a2881070226395427980ee899312b43fd88a30116041c08989171cd213cc7c244ad8346067c02e805b00ae3c1473482bb01fd121e0ce80d488571fec0474197832e3cb21cdc4a709a2135c79888171e51070e01982530506002c76d419780ba00cc0ce81a3038600cc0ce81a3032e034401a80cf094e135c798825305063ca440b8edb113e0ad63f8800a832f1a1c0ce80491db60ad40258f29218e1a1c8de400381ba00cc00181971e5a3d0402e839b0bae173401a85008737431c96742b581aa094c1cd419780660674089819700ba1a1c15a8fab09a200d406a80290092094c779839ba27a002a15ac6870066067415a8181220a0354014804b0092094c7708667289d0ad6343805d24fa4fd20cbc033033a3e547c284d1006a281406a802900923d8c1298ee327ea4e04005400381ba02d40f88197000651447ca8683056a0e5694f93f4856b00cc0d081a31ec610240258027038201548b842afa20a060626884d71ecd000e0f880330342068c0008029000600c4017802d055e) (q (ReplayFast.packedGroup 6 0x3e660978155035617a46e24f95888e122a37bc6f7004e03ec9f34f9186560e940fb824504cd3e3690882408b8b17142c44f898dae4fe27c2c1d518953e06103832a9ef3081c1984d8f904e3de41d6834f10ae0f247b18c930e8a02dc6c74f7d825e05540d581a70bd202dc64d4f798bfe17ec7b14d8f8f7a0cc435c8d8e9eeb38f46b08bdd19fa32a462583ad048e39527b8c21d0b993db67ac824b87920ba410086d7049615cc0a8832a9cab039472a4f6787f220141d68b809ec70eb4712834f0ffa324a7acc6d50f753d561d6834e9bc31b6428f85f91bc13d2e0c894389e8f11142824f418a22104c25e4f3d8de6147c3844f318c3a1bcc7984f398b7e173c270416f82aa0bfc0b74f3583ee0cc2798c0fd27593cb60fa8e569e13083c78481e49e5305e43f84f259cf20792790c4b724e13c762de93c69e330e441954f15924e1fdc1a74f1187de17340bb8213054a036c8274f0d8ed21e92784c19f07de05dc1b28d151e0b1eb412683a4841f0f14107873d065939560cd931510ba39544404f018826222425e4efb8c324eb277cc7c7194d38b63098e2c9dab3b543d243fd82ea0ff277ac4451de7148c24845d7819a175a778cb6d01ca2e42758c0b11d613bbe397832e9dcb1cf43d34ee3841e1cf419847f58fea20da770c59526513b7e35c87b09db72fb46ec8b6c9db3315c6ec8b909d1f3a3c638416f82de4e72738c0f91ce13b5617482011d9e4bb488a4ecf85d2080411d4ecb8a5a4672763c2e90ae53b061c1829d06953af61f081ca9d6b07546124eb1878e05342eb40fb81f64ff2756c1a105fe4c9207bc2a507060d4a078c0f701e10836106815106610dfe0ab837e9d5720cc42b87e704ce0bbc753c1f706553a8e07283e11bfd3a7ea0a8e9b90b220aa74bc83910c2222c16a4e938a4e1b643804e8f9bb22ea2744c52722653a16106910a9d071d1c1974e7b90ba209273cc1770fe139d621284dc9ce303cc0134e6d816214f2734c39907160e7c72540f181e2009a732c3010e3939864fa89f90cb9397625086b69caf0bfc0134e55854a0d140e2491392262092729c0db0229244e98a81ca8baf18040de45c58b9e140226fc5c50bae244c26f4e4f8096124a725d337217e0e92723c2cf05a2315a721c04922c538f61ea8e3c8303058410981809c8302ac893932c9c7b0f4c6634e39836a4caa719c40908161222716c0e5039538a60b381c49c4b2f3c1a78dac9c4333ec0728c48901310344044e1ba62e0fe270bc04b0871384e21284d89c2310942b24e0b813a0902703c6c118dd380e12691e69bff18440e54dfb87ae072a6fbc3cb019a0a2a6f9c2e9040215cc1954def849a1ada6f5c1670c2207226f3c5cf09b1378e0aa85649bc302c48574ddd8412090a6ecc5ef2841375617186ed0e0537461008249262108ae32e8d1504560d8a6ccc3990519363e0fb826a9a2b1d8c3b3865c990f0b7c48b83910fc931be05d826c985b0b8c3844c2b8a1a3056040811c977b1bac377865c974f05341e381bc96670ba45994b378a461c22599c09d15b708041214a638c32141a52cc3c505be083c12482869413148c38046ed8dda1bc432e473187c21cc2502c689185527a602893308ee7185c3b9467187d219c20b5c03902d503ae23e80ea8113118404449db8d124fb218fc3b1063d268623092ce92b71a1c8df48cb88e2232a4acc45b20a1242e027890a8fc30b7c3f0463d8c1218f205ac6630169255e29a9416929b14b4a09491d8bfe508a48cc3c72699245e1e2934a89c711f4271490f80724e9a47ec05b206123c6030932085f707b417d4893876e224a411c6171045239e30b84868b4f0f242d3453d877614f227bc5f309ed09de034827691bf11cc9a748d987724fea3bdd0dd0ef61e243c392948fe318743f841978cf2065a06ec67b01b923362058dd09193180ca0c48a780fa2472450c0511199224e2f6943a856317b4158943a82b305640de486b843a456241fc7630ece1b22411c49b0a3a141a402c3ab05a20fe23fec5e928410d3e2f6834e8fe30fc407e81d28fcb1f8432e87ab06024c923f0c2210de24cfa357c1890d5d1e363f081c88237072c7fd811a8ee7149436fc5070b8218c2338c2e526660ffa31ec593265118d61f68ffe8c431cfc9de45cd82ee0fbc1b045a78e721eda2b9c399071208041434559857e0b0c05292fa8a7b17bc0d6451b87260e1c17486d9051513ee85c856d216113de24d851d09bd13265d680b91ac912b603a9114890f17cc28e863080ef01dc283442b8dbe1eea1cdc14f03790d4628f90ae869f02e40d64077a24e01dc280431b8656051c87a42d587a60b2c12383f9070a0ad619b82a4832f0124141821083030d441c0834e82d7151c18d813e81d719949a7878f26890376027909681af17e424d8904816b1a143bd86a8811301a496740639142086202ac51b0ea100d619f813c806701cc0c540038112000c02a8df7006a37546fd816b006637fc23b80b51be612440318687246211047298dee816b000c0448dfb00aa37dc6ff84771bce00d46ea810b02d600cc0ce81a30816065c6e88de3052a366492c8def109a135c43480d704a60b5202ac0550006022401a8dfb02d600cc6ff80eb1c0e1a0c05a8df30816374415a80471bde45ec6ec40b58bae17349ff40558006022401a8dd51bf6) (ReplayFast.packedGroup 6 0x15cc1214d8f9ca63c245238a4b05d2080411c8d8f0ae60794049831b84020f1418d45738402394c52c83c503260754198832b176a1c7c78a85729f2339c48274f0985d239061e283fe89f7214c10081f1078a3a9c0378d8f26d6390432784fb06373c249968399063513ee7788b6d175206442c68bd502ce13ec8564f8d9fd640a408790e89eeb16f42e0850a9edb3fac7f1810520093d9e22286190a01363e10083c5008200fc6c745c58c3217120bac61d1ce2074c283817522e53d8e3e38d889e2b17bc1dd86b90db21ec478a8d749e13031c7844f358ea61f12792c0db1e331bcc1614a599ca6362c1e282e707fe0f441f58a589e130f140d880c11cae0caa780d3bb06a5296662582011ca6362c17383c507fe0e441c983e906564cb467e812f016206c47168bdd106605544138dc50bd206a23f2ca590d961f92763c24304763a9e03791149cc301bc8974e5387ea0012725c2df049221da52cc6d314b121de1f888769b1f4cb41cc832a98df033430090ae985745fc2c44a9785fa083c8fc87ab18550cee7168c4a855f036c10982c0800b00140a682af0792180c0de80b103aa1f3c46493f91eb21ce439987430d721b5c3638ca715362a5c32e833b0dda305617182211f1a0b0219dc3d919f60ceca0a8a9590b220da43ccbed1c5a315a19dccfb1c5a3122002c2af0676001416887cf1f56329a153c24718dd001615787cf152a0abc3e7833b000a05a47d587411ec620ac42c8c1515362a5c653930705c607941f882a70d7209b412288778de64d9a153c3c90f6e1ccc3a18dd482d30f247ac40058676305415783c907b20c243e787411eb2035454a8f631b1e0a9c4158833111a0cd417e88591ece0ddc43c887727124edc00287390b4e0cb43cf86cf0d8e07bc3b187671a2a39847da8a12800b0bf419a874107921ea41ec830919f636e46538dc3260e38b412394151892099c35c86bf033e05dc1f787b703fe3e4406e8001000a10640b4903e952b3eac5ed47ef8a223c02153c3c91eb203543a08c1507b23d8c6c7882510561fdc419885f111a21647b38fab054d1af66498c9b191202e47a042a783321d041e483d9152a2a6467d8db9194e370c6af93071c5a091c16a8267282a312444080db01be038c0fb866d0d721af417782f705f20cdc196832b26ae0a9c30e80dd0b821b8c373850b0c7e214c3f7841920ad363e4138c151efa363a6e8cbed0ffa30f260ac3ad07562e02551c3c908550cee15783c91ed90c9e19586d71d8d0abe1ec87cb153e2a8c193819d078e053419d8ca907560b447dc8fc1055e0bf448c832b0e7a1cbc0fb8c1519fa0fb411587ad0c96392a60ac2471ba2215413342af8f960c9c19d8ca905a20f1c0a68fb91f820eac5518a9f07b235847ce8e5305c607546258613182a2014753880d10aa0aba753c61303360b8c98a8a0b0392036c0b083390de622041608245032a0b0c74bc2331e313056445888f262a20440e481610de61c242868c150329394e6b08ca905a20eac1ec8cfd048e0754625819b1c5a03947d24c878a46124a615c2fd23f20fb43d6822a86771f2c1938aa3153e05341e3820105d20cac12192ed07320bfc04b802701824cb2193c33b1e4a0cec3e58c871f8a2f7465480b705a22a8c54f83d918563a9c1718f9d070e0e2c74b882b10221e9c39783270dda090c16180811ca53a5e7ce82e315462a7ca1087fd0bb6371439f856309d214b42978e9698572f7465480b705a20eb45518a9f1f3220ac40882e30f4e1cf439783290dda090c61587089d4f32a405b82d1075a2a8c54f8ea7048a0b8c7ce8f091056204442c82af9e6a1cbc3768dd50e121ae4286826b023a07dc1574f3586620cbc0fb830104d63c4635c8dd49e133e741718aa3153e50843fe85db1b8a1cfc19785630f460e44180852d1d2f1dd43768221057d0cee3e58bdd190e32a405b82d11f8a0eb41ec8cfd048e0cec17e8dd1104a21547be87fd04ce3cd46e24dd1a62a21747168f1118950cee3e58fc507b22f746438cfd19520b441d681991ac2374419d8c4b1eea38b40728e969ba332a41238bdd016e0b441d683d91d4e37447d88f9886770e1c784833b1b8a228e39f815506610cee654824717ba02dc16883ad03322a8454e83d90ffa209441588270fee2174461888110b2223416a82f9282a099c7b380db0cda0cdc19c833b01b20a9c6e587c10dce1b9429588ed0af215ec451859511d53c2619387a69ba30f645ee8ca9048e02dc16883ad03322a8454e8dd11ece3a9c7cc882510561fdc42e88811022216416a82f705f20cdca0a826701be038c153866d0dc61b9c37288d50e021fac286802f02393a9e05b81991d4e099c0fb832b06620bbc39f88811b8a20943fe4ea78332215442d88810fee0bbc3fe832f0e7e37126e8c0b70332222c4468881104e215c1778f7d1d4e099a643cf0905be1f2c7e28aa3153e374435c86cb00063b3c1108c869fa71a5c3ba4c878da64f5c3978c869e130f147e287cb15462a7c7e982fd1e113ffe3a98fd58dc61f127e9ced51f8936661e28d9906553f3e04081949f930ba41444fc58f963f063e78dce9f7b1ce44644fb9816202ec0de86011b753ed605b83c90e82169c7ac8f631f631ae474f4fab8e721e9a7d4c6d70b4d3e9672a8e979d2e20da7cec73d04120cc279ac73f1e69)))) (q (q (ReplayFast.packedGroup 6 0xd8a729c33b17220f8c1de8bdd04962e041dc8247059a0ad40ed8b6d1de2066c7168833106e1f9c43082ef054a0cbc10981930af10cee729833a8fd3147c3f44ef9848e099a712d0af09b2012c8b1433b83320ad4125833b1b16335463f83b91bb202dc1668247104a20ac42c826703ee0cc40a881431c4a0cb41c38a471496415a712c2ef05fa22041ed8d3e86770ef478a8e2503b60ad41f18ef9059a091c7be82ef048e0edc0cc88810fce20944198dd906753df605b83b704960cb419781f7225a3df277cc24b1df232a278accfd1f8a38963d382b5856a389476dc00517693b66125800518fd39560028cd49c4b389439c82b51db23b6c12382cd016e0edc3a187330e8a0f240cc824b061200145258a471afa0f8c3fe882510563954440885901b60394177826d04ce309435c81f70c3a2ef419593ad01aa187439c8d89079206340e9839307de34fc3ab93570e8a35f439c8d89148e292c2df85c1212e142c35b90910d3a509276dc24b18fe1f3c6534ed999aa1f3c67d4e25856a3892747d127001e458a72ac3e3048e0b34412882b104e1fdc42e88811022216444682a9054a07b408a826d04ce1b9c372805b0cda00bc0ff883d263a4ed417c82d514924c6a712c24b000a362c66a8c7f077237641668247016e20ac42c826d0d721c7c63f8cd5059a091c1938d75148e292c3e38d890e7a1cbc5de8e218a3e1c02254c5f909b10c9e1dc88d92326381a15ac1db056a12a419387450e720ef41258f590a820cde1f18247059a0cdc5b68ef1178e38b405d88371022218408a82a50102084c2bcc2ed04810cde1f380d507c6091c1668199076e02dc72a85791ba2209442e82a5215a305c19b88809ba30edc3fe8e248af306641f180e51c42305c6e88757104a220417683370672414c835835f20750c9e25487430e661d1439c8cef17221ff4412931517f60f9430981c9141620ac45988c30bd202dc1de824b1eb20354193854185da0ffa193c61319f60f9c66387570a8233d42bc8e55067e0bb4829832720d539561fd905a8af33d646748a13141e2ef406d82c9021615e435c87028af312f425f8413092a33842918a628a831d64295859702ce15e2254c24b17020ef47ac80d504960ef47ac8c9301721d1464d85e918ae2fb41f080e503321ce465387330c2638b44198837106a20e4413881110ea24cc1a7891706fa04bc17683ff07220f9c1958c71271a1d5c3e28e55052e046482e84a90a8139566538c710eae02e41a587971caa3a3c25690929d1f02e482c4e55a05e409c193c69f0edd0ad60ed82b485570aac04642b5877a0bb486682ed1db20ef438f83ff04960bb489c8e8f07c60ef41c890dd059a091c1938f15065605448b182b517ba312c1db8f7d1caa209215ac247059a0f8c1dc90d116da431c76d819920b6209442e82b51101434612382cd1c5a20dc43082a50326084c11c4f15848e0b341f182ed049607dc10391631e2a2f7462590d103320edc71690e120b53c561768f15059a2db48638199225e416a78ac3b9048e0b341f18e55104a21546ec82691c0e1ae472d8bc6864f0ef41768391064e07dc78a513981ca312c5f690c71db60ee41668247105621641368e070d7230d472dc51f0e150c9e1258e8f07c60c9c86e82cd048e396c871912f17ba312c1db90e11c5944be12382cd07c60ee48708e2d218e3b6c896ce9b04cd438641988370fce218415a50dd849632a45c08bed26ca21e41dd8613106620e449089330f623be435c8703217f1b8c3e290b98ea61e92193c0e5064e0b345f64ed9877a1c7c1258cfd141e284c62b8ed9105e24a41ff88d907ce33a485f851f0936036c85c44fb905e13ea85fcbfb07ca42fa869c6750e01434665480b717b9431e5f680b716d9431628f85070dde1974364867b09b1430e123882ca173331c1ef90b8a17f33f45fd8ed926de282a85cc24b19fa331c5fd8ed90c26209498a81c90f8e059c67d8cf50e7a1cbc5de8a62a16716f42b04e8f9ac23a3c60b90b1904a0f8c856d3151c590c9e77880e518963b6c5f683bb105602dc123885904cd0c6e29a858884970c6c1258201078a053419350ab8d724fe2852c759213b14ac3c6c6110f192a8e12482db050d092e18d8aa304960c6a82bd05703c94266893800f2215425e2d185971ad6360c22285888a8315044415057831a3e427f1c5231fc541460bd93e2a0970e641928286a0930fa41ff503f8dae40c692083fea0530f143a186dd0f6d296636b8702922f02e40d447e587760d3a18dce530fca0c6c52c8f63078a0e44100832b122e1cfc6be85e70e3e08041c983c5029a40a45da882f077624a43d886b905d20a1a814c12f029a2ed47f5c3bb26453f8e22385049f8b1f1c67d47e586361f941c883c504023c5678a832a9f731b647d2c51f0e0d399629987610e5e39927b3d3d71cba19726c7c51f09363d9a3f2c3fb06370c6c7d28e531b1e291c52587e49f6b1a7c3d24fb1878a05342eb4fa585be0c6a163c0fd058d3e661988f158326090a3f2c249078a080414386b900061f92720cd5f0eaa356a03cc0790fe1363e18d82dd1c8115ce17e836089f724a43d8431b85d2394c1e28f091496291c6c7820109f60bf4111832b063615cc0f2431b82ae0c6a27dc2e91e12363c1008f1503ca069427d82429e2b3c2417485738402) (q (ReplayFast.packedGroup 6 0x396a215c3cd085546de9978e40a36705dc82751a78406025c1215193840a1d3a8bacf11153d27062fd89c0a2e7148c385432182720c828b8c03f01a145be1818364a2b31b547b6513d8daa1ed289cc36d06e234c2897c3731abd415e1b69056a04f409c412491d8812103448c891c8db717fc36d503b847640ec12050e18e6e1e8286ec1f706454346389876e83031fc40c080f08db71b6c39a87b4a19717fc36a83509c4b17fc36a849b1c49431e39b87a6a18b1cdc3da430d862a0c348658266808f011c929935ca0870ec482150ad8e2619343b75097899a424c792430f861e099a435c3e50c260b841f4821d10d620e449983ff07120e2c1b18fff057d21ae17083e50c2613340e480db02c221ac31a509387163052435c39910d519c63798670a1230b8c43b505d8e3e1e9a82cc30310d5415e1e98804a0932094414888110de0952821c8251056220442c902ea077010c162502f87060c2c133434b86961f1410986e30ce1409e440824510ed08a611482bc864f04bc1934fcfa62a1332505c3e5104a4c545054e758a4e39d27d2c17f1f33186431d4f79827250427b6c6f31f49282e7928a0a9e971cec3d34e41876617a409c81aa9bd70f746f54c2b904e06aa18ec82910de0c721a6c1670c220d349dd81c8982b0b948244ba7817213ea190d3490641291e39d865c925317442e5858889f717bc1dd84fb0a79112e011801501a10ad602480470655092e72087570eba3722035c3ab04d90016494844b000a291c525806b174e0f2415a824b27f2232439987431eb21bb460a94269253112c15a81e51eda0ad4171844b000a292c0f2806b07921ea47d58f4b0f7224a42df88771e5230ac1cc87710e393d2e52587a90e661d0c615c2e307e221dc07882211cd124a61048f989233009400b80ce8e8b184c1f281c88ab30f243a285fb0f7913361f28a0a88970ad41f4806b07920c9617283fe84bb1bcc9d6425b88961242116c3d307f101ae03582e30569055e22281478c3230aa078c0fd0de60b0203cc42526c501ae03582b505fa3d2c435406b9f9e01e47e780051a7e24a40ea8c2507ba092c63f806b060207d448c82b50c26051c07886f314963de2078c2ff06020e6417781f5064a03c20a3cfcf1ca903c638f819b0772292c39f873d1afa1bb42f382c301b6072c41989210fce23643d88d7504b6097412b837f0ab2410a035cfcf00d601e60028d8a80d73f3c72a89191f9e24a415a806b045a1bcc26683c7065a07bc197814702ae0ad40789429058201e4013422d9f9e0ad439e872f045a3c4426686ec9e231f2c523422d92523f3c03582b5078e24640ce8f15049608b4266c7cb149508b67e0872f0e7a0f1c32e87030e121b8426884cd06fe06f40a380f128520b04116802680d70ad412580051a7e30941ee806a92333f3c49482b507220f441f88005184a00146c5824b056a3954035c3c7029a0cac4448919148e292c39786ed00d620cc4908f1080d7184c50581c901b601ac11982c09e23246439f8d7d0bce31fc1dc8a4714963c427e7c929078e412415a4fc5849e50227e0c1f303e20afa76dc0fb1db53e3625089049f0303ec15e940927d13de67c0839905fe0b0c07d81571ef13e061e3819d1ca63c54197832d028e082407d865d1efb08841604f718eba1f12115c2fd0e7a1cbc1154f158f5a4db2494cf15000a24a45da4f6d85fa3dc2494c24b000a31fc6c58dd9105e24a42f783b9056a362c5238a4b1caa1e9c788c71f0e7a1cbc78887b09e2b0ad41de90489db70b04a148229004d3b66023804906613ad61e493e49cab395474d4eab9eda3e34080810920c10dfe30083c706fd3a6e7e08d8a9cab1f2c7b14e53878e055c7c04e4784260d82643c5070a0a128497f415b8e7e17f40ad4ba78c062e9a444c32b0cfa0cba193c1611f9d0ad61938889000a222466a824b18fe0ad49fc86b913ea0f1c7ac8d7501763ad412383e301ca38b4419883710ae2044430826b022a0a940fb8081042608fa193c32703aa0ad2507c49b0a3e141c37590c4864f092c44482b5190e0f8c50783271c8e00146124e478336091c00289191b160bbc1dc8dd18d7a38b2643c8891ca927d672389f519a90c9e444871f064d283e63f89f98f9632a2193c2b5078e092c002814d1b16335463f83b913ea091c1f183271aea18040ea81bd184a02c40cd8eab1c5922260ef82b482b7056c98c46bd90720e1219dc23b048601bc9b542b58d7a0ad476d433784da49b442d85b9111212fa15ac2ed06760ad41e487b90bfe1d0435e8b9104962e041ff83eb0f4e0cda4fac2cf059a31fa35ec9f90d7a0cec1e482b50e821edc3dc86b90bfe27d476c49f99caa1af619d83c9056a1d043db8f590d72283c35e89f5876e02dc16682471ba221e674d826c8d7b283c15a833b07921ee42ed85c10b7a1edc36786c70d723d643a0824b07c61af441981db10f11af61258c9313ea27e441388b1122e1af4097832f0a460c0432e8bbd088e1402507c33b07923d643a0824b18ae02dc6e8882510564c5442c88b303b60ad419d83c90f723d6467487b70d721d04677824b18ae284c50785c10b7a1b3c5fd861307ca072c06d8e53065a07dc643826a9ca70e4418083ff177a1bfc2834c878592042c1ff84bd07221044209832f19c2064c643433b8676394c76d4ef18426) (ReplayFast.packedGroup 6 0x19949fa86a90f123f7286fc6790cfa256c34491d91e3d256e9f68bf71fad229689a949d114a3d3c77f8f4d0cca256c7a884f321be398aa4fc6870d123c1aa4ec7ad0f5607bc204867f0cba1a5ca4e8eff1e461e24356549da93a2b24a00d4011ec152767c580691ea63b9c7e15135a26a3d3c7cb84c70f363e2a89ad1351eba2b247dd54998f2e461289ac4c7226a5262a4dcfb718223e8aa4cceff0f363c3aa4bcf8f1ee61174700549584c22062a49d49308b6119483f5493a0f611c484254838cf6520a8c2c66508b64612a48c6890d51018e3448062a7cb0f242fa93e4a6ff126c9bf5221806219ac210490980621a1c91092268067073c01946e985321a3c10c89090dd1523e034829724c2219643282d2a1b71a5486d548d83ba30caa45c387071221ec4538360a36f46dc1fc45c78b8e18c2a33c3bd28ce0ffaa44c5f90abd40c61df9030a90f231c315528f8be64a3c318548587861edaa41c5f1263152067f5936f039151fe36a90c4a8c70f0c7ac545d8f9a2afaa09d45d28c61b54a3185e328262acc1e187bb28b9504e2f194130fb22afaa09c5e30bba2ae4a31931727cf1f4455946f58c3e1bd29a2c3b303553fc67f8850494b30bac52c49178bda245a934c5fd282537061d68dc09f8b0f349a24e2987ba38a2431c0f51f890e7e1cf80030d720e3414542d590c60b52158c3b7056148ee1ef8cbea41f18649f3511da89e4fa4808d01108da408286cd20f21b2447414b90eaa41f48ec934920ea8c30edc0d653c382fe4f0a6e0c3b728c136766e08da30b2636726e0c5990b3e370253fc809004d0bfe2cc859f14fd050e0a182fea8fb19ec21c4ebd81ca3af2a3dceab020e040c0858fe6a8f3172c2ea8506a8ef18642c44fe1822604447f053678b8e4d9aa3ac019001e033aa39c6a10cb951c6679859319f151be6c085931b0d51b60258434a70b51b492e4ff194c6114a70bc4d71c2d3d9e9c2946d02263fc2126c65d049a3d9aa36d385222151aea279451a022514481054698b9e17042b151b387de46caa33c391070e0cb29d9d3b30a153a161e282871d0a0a2aa32c6030f79518e2f085e3158151861dd8c82a8bb178c2ef8ab6a8b31f34a0c545788ea4aa22acc6d70ab151562f1890692c7258c287895ca8a70eb40d6544fa89e4acc22e92caa8a3116c80b544f88d211d4951544d8bbe17746b8544b8f9a35b2673c5df0bba339a76cced9223151269c181bc85ff14d417f54478bbe177459f544582fe15ca92dc67524b61b82a0cd4191675510e2f085dd1b0151063ab875d1b0950ee429823ea8730f9c1f48852a86b178c2ef85dd178530eea1a859b0b4230eaa1acc3f0b263112825c3c520954e0e2de9382a85717fc26c542986be161a29cc1ef0a71508e05c8b5ca833143c5a250a79ad216946c242ff85fe429a480c6411201505e2f085e30bbe2f2aa08c5e10bbe2d1a9ffc011001e03fa9fec5131ac94fee2f085e30bba2f4a790cf2125154fae4138892a7d34b0c96e846920354f9e9d98500a7c719dc2184e178cee385a9edc3ad07560ebc5c253d9906207229e3c0bb016e2d9a9dec151028639c29b6d36d1b0a16846bd457d8afa498a9ddc1790b1101d603980750ae54eb605c8b76a7570b3466944e58a5a24142728588a74f17842ef8d78a72314546cb4e57a66e395c1d24b35a86a2d342d28b34a70b041c085901aa4770a6414a923aa4d30a8c9344c6f8db2147c63753838b8214029bbd3771afe167c6b653818c1a071a66dc5150a26336a9bbc5a50b42359a9b6c59b0b2635fa9b3c5cf0a153a0e197871311123a0a9b2c6090ae90cde1238336a6bb39049a9d36f1bd5291e3968a46a18b17ec8625049833204e48248e40a69f17ec26187b8863b04e418e8e40a69b1c94190534b85e24bb2991c3c107fd48a633e8748a41b48a49068d32a4531c8c991494d8bfa2532050d229014219728dec679042100ce9a4803286b346f4699412986b204a29a4c021003603fa050c0a1004a03fa9a2c6dd0e6a1eda094c129060f1c6c183533385e20d361ee834ca2cf0ecc2f49166a66306640cd8b6ca3df17ec2af50598cea1d3a821c17120b10c3639f91ee835f0664821830d035d175e1e585d6a65f06340de41598bfa0f2c0638158a65711342c64f7187be3dc2994c3e30c26046e072811a9c5b0f8c71653258c3618ea991c7211a4d4c861e190cca6370bc4190531787862702987c19d01ad4c0e0f493eb042d4bee3b092faa5ff1d842998586a5fb1d843b293d6a5f71d9436447198d3a1c62976c24707621f9a6fbc6d91bed4b9e1da87b0a5c7190433c833aa5af064c0de431190ae1f9c1888268a59f0bc419b4ef1906620dc3f3886105de3bc41524e1b86da386a966c3cd074949b61028288a4a7081411d432187660c847205241a6de3a8a914c023003a03fa723c38305de391c152520d8e4a37128d7c3db235d44e61ed82f110593de61d98e4126923de27ccc1611f3144be8978d0f22723412897d20d227244ba906cd8906de34fa903c30506c548163e58c4a886f16f421b520385b608741f6933ea30346043d251ff8cce4e448fed3810d49004e010801301a147ce1df8c149ee3183c7b851e39d821f128eec4450921475e38584f30e0547563d485fb0a5a498c2c451bf904e39028dec36d1ac146ee1748e5b8db2))) (q (ReplayFast.packedGroup 6 0x3acc78384690d1e09f43fc468f88d200240468e1d005a09e47438eeb1e3e2fdc479827d908e09f478743778d0201947fc84e906ee1a5c7e88e0f1dae3e7c2348ef710a24c7490988f3098f00240468bf71c9200b47ef82791dd63aba1bbc0651ff213a41ce839706c21a8c1bb833f1bbe3b2475f846912521dc49f7868e86ef172c2e885890d024ed498e88f30ee20ddc26348a58cc21a92263c77700ca3e3c7cb84c71bea1ba623e8f8a86ef1dc43bb8681276a4c7447988512426213c883864100ca0ba437483770b57380423285aa86ef01942348377292e0c2445046e980ca1ab47008377011a0c2401482108d1f1ddc6ef8ec91da211a426345ab9f6611a46fe44e980ca090214dc34102231ea43c28d410f96358a045c08b1bfa3e2c22e8f6e8117022c6f884671ec9022e22c84731be901963d685d50f560e8c2e583970b860e740f78233046e022c14d819106c20444274840b0d3a1c64660876f0cf21ddc2d584eb09da01947318f271dfe3d4c7a68061140916ae5648f6f08da3e8a032c0651e1e3cdc7628fbb1f6e1a2477b82971259019623884771d763c0c7958f771ef63da403286b109da1ba473344e9873a0e5c1b0845500860e843d585cb0ba2527c2c484850ee21dd433f84350eee1a5c15f868f09d23cbc7838ebf1f2e3e2c19f829708ee33147c385290b32331a274c46508c23c3ca4d85ab09d11a3e7a984651e9d13a603488b51d6e4984768411183220a6c04582330222172c2e88591293e0e741cb836108aa12143478f8b264e3d3c7838ebf1f3e212419f8571234a357474a855d0f450446119839d072e06441b0829b0116115411b80430742172c2e881ef081601c42c5920b08a60afc340864111b651e40c9812d004e0294452858f086a13a423b8f0f1e6e3d4c7e18fbb1c760d0414b811115e122964528ac988e211dc7b448db88aa01c42e585d10b16482c22986410d02102c1d085d5073a13b40c9812d004e02bc94888a508e23e0c75d8f031e9a3a442b891a4914b3d4c7e1878911491e063cb87811ec122967878f371ea63f0c7dd8f6f06820a5c3329233042d21263c3879b1ec113a61d08397057e0e741b18faf1e663c2c7a88fad22020d0414b8cc9226613a4108468f88ca11847878f531f86526c0348789012216ae3309232890b121422d84651edd12167c584711ec90a6e0c882331e263d5c764829b1f1e1a540c98fb310923a8214dc2371e7608cc789808b03220a6c7898f571d92115424284fd0b5512167898f571d920cfc1ce839706c211541d082bd090a16ae7e581931d4216ac34791a50ad60da22d5c7bf1fa1121620587ad0f56170c0f7869909d6330432e8fa71ee619e481c8fc70962330a14dc2970909022e119823705363cec045931d1eae3c4c2d581911d9116ae03288b5067e49847c78215090b4c0c7e5429b8116211c98e823704660e5c1ce8485053623d49aa819106c216ac3449259114a01948da92611cc63d747a9827d09fa3d3a452c7ab0b96174475c8e511d8a229476b88db1d7e1624034877524c21a5c76848db8f5a17541d185cb0b8607bc205869d0e32330433c867d1d763b34769866909da3b0a452cec506824ebc10b8ebf052e13f476845ab8466064404588471d6616aca4f8f0700ce11022d5c19104663acc77f839d072e0d8411b808b090a0a6c47c913b1222172c2e885ab0d3a3c8c787858b0ae20d0c04e8d468b57229420587ad0f5607bc660865d1e0619f478f87910b563c8c1a1870f0ebe15c478745ab8f561dd42b585aa914b102c3d687ab03de1a043428cc10cba3c8c781867d0eea1dbc78f856b0eee16ae78785430b55225634e85850ee921f63c487871ea5121698e8397073a3bf479386891dee3adc24283631e920d0404888db00c23cbc72f8f271e921e240218f3710fa3cac33f84830b1e13f421a8d4b09d23ee4108487d851e063c7454485a63a3c9c44a88f526aa3bdc75b88470f5a17541d185cb0b8607bc79b887d1e5e102c34e887b0e32330424286790cfa3cac7998f3f0cd23d12045c23711e6022c79d8f27112b2b2479b408b91e62254119829b1eae3c4c4528f8f25de08cc479829b1e2622544528f8f01163f4445282331e263d5c11b87ad0f560e3c1cb81ef052e0a547e58e770d2e13cc7d383ff1f6633047b98489134a197433c867d1f8e19a47e64cc18f5a1eac0f784090cfe1972334c6690a8612c420d48a584663c4c11b87ad074217541d185cb072e170c2e881ef081622947b98cc11fa21c6432f86790cfa08147d9855f1f8e3f342a1909b083600dc25384b11c7e3e9c9088485057a39dc14a8cdc998308cc11b88a51ee610042058f131eae1eb43d58397073a07bc3a9869306820d8c660865d0cbe19e433e8fc71f9a1dfc38790df1f964764981c29509fa39da8eccf1306821a4c0388217109e235c3af856b013a482a86fc2970d624c0a660cf1306820e841cb8699057e3f2c14b809d198122962058f131eae1eb41d085d50f560e8c2e583970b860e740f7867f09061c6432e8fd106c61a641a082bf1f960a5c660429b8f5a17541d185cb0b8607bc452840b053619fc38c90df226b1ab43cd87891f85437ea008f528537437c77f829b1e99437e20587ad0baa1eac1d185cb0b8607bc86f87190cba1a0434c91351ef63e0c3c484c6a26b) (q (ReplayFast.packedGroup 6 0xc43d687ab0f5219f404d86850d5223d447988fb26aa4c74909937b1a8a43cc29d84a70e9e081c10086e11e2e021c0468e1d00ae446472c409b8cfa11d433287ad0baa1eac1d185cb0b8607bc04d840b0cba1c6434086a911f6484c0e044438a760ca43a7409b88ea19940188f07292223ec909809b1f1509f63cb808a83833c8c088c05b045d02163d685d50746172c2e18f831eca01ee205871880c70194120808b00c601ec0e08085016b1e6c3c88fbe810b022c032824100c601ec0e0808508d202d4088802b26be4e8a0e0c0850aba0702088c0650482044466087a90cc2198c7228fd704f2135c480411181160194120806300f6021405a846919be524205ac46900ba330478780b50056387413c88a11dd63c7c33188ef11e6211c4688f230d2e3c6c47589a11cb23c2c2658ed8816b0444486827b0cc63bac78f408588d201740428f0f1d0e1e6c044d35f279d0216234805d0876330403280b509224b24234802d010a3a7474c9231275e3a9475786610d2e022475440b588d2330402880b5005a021474e827909964ebc88c8eaf1c9a1a5c0938ea8838310ec33f805100ca10e499385270921044678b8661121902d6234939a810b00ac0168e1480f7018c032808b1bca01946fe84650f363642031c06500c637d466086991c12172c33f81ef0812170c3d685d507461c643df8e0e80c73304032824101161ea4031807b1e0e3e4c02d827b12021bfc26b8f871c5e11ec08787970056454c356407b80c6022c0328241198219fc20884090f5a17541d185cb0b861ea40f7871900f609ec04288a112020bb418484d70f021e9431880b50fc63f0c7d786291ca902d613e8e1d021e264203dcf17023e3edc02d847d1dcd018e0458065048200d40888cc10d32172c33f81ef0812170c3d685d507461c6403d86610d02018c3c480b50d4a3c6c78788f311f61ac423e938b242600240478e1d261a3c2c0848e59039e4ec489340638cc233043408f231fba3f0c02d847d10924a1403188fb0546484c74084e300123abc0e08e488223198404580650482330434080351e0e02d47cf86971f2e044447988fb263a484c47e8e6b00e63e2c23e84e300123a5471781c184f202944f441118dd2276a05ac789246643ca04dc47d2745022e01a80651bda3bfc0458f4d016a3d3c66086991eba3d5c03d8051081207bc04d88f311f64c7490988fd1cc63d4c23e84e31d1a049401380a50012389a04dcf570222026a05acf5700ca37b477f805b08d24fbc04dc6ad0f2a3d4a045ceff01163d3c7ab866500ca37b422e869500b622f2045cf571dfe07bc01a80651bda016c0458f610d2611d422192268117102c3d685d50f560e8c2e585c310f6161434e871908aa1dd43b6865f066a1ddc09e8f56806b019427480351bda3bfc7ab8eb900b61a240458f61016a026c7a681c1244d110e02d81c191f6484c117409b80ca37b47ab80b500b61eb42ea83a30b96170c0f784090cfe1c647a793ef0b9607bc20485c30f5a17541d1867f0e323d3c0328ded1eae02d434487ab0f5207047af809b040209ec9148f5b0eee4a120e0c8ef1ea5026e2e581ef0812170c3d685d5074619fc38c8f4f1dd63a34016809b1ea502d623a84691e9a3d3c34e8cc08117019401a8ded1dfe016c75c8f57246a214498e921311e6022c08880b51ebe3bac9e78e8c811713a401a8f5700ca37b413d8f5b0116044623e8f528117198477f8eb9246a4c7447981c0810f00ac330945e806b13a403287ad0f5607bc01a875301160444789805b21e6212c42892130ae23dcc2008031011a021ca4b846f08163e9c31b83090d461fb410284430cb91fb634981e9058a08447e6865f0cf21c3c7e388ed0d6213ac7e546a3809238fc080868f89da39da31bc7850fc515c678990f310a2484c3a98cc10886228418487e3098f1e2c7d944439e26016c13c8e3f0056021c080810f1cee3e9c27684f30d45044601a87bf022109f67858f031e0e021478b4111806a1a14274808b0ea60e741cb836105d20bb413e8eb31e3601641a186fd0df63c2c78b847b02221984353879f11f63bac90993cf1d0d09f602d8ee708fa11d42348f8b1ede3eec34c8cc0811701947008de51bbe48d498e88f3109e235c1a087890d12019435286370ebe15c46fe403589d20e741cb836100ca1eac04580351c0237946ef8e0f0d123bdc34e931d19821dbc4798df10eee1fb46fe403588161eb42ea83a30b96170c0f780351e263acc79180590d3a1c64660867d1e063c7c1178f0f08861fea01ac05b006a1a0434e8fd11dae3bdc428931d242623cc263847d1f8508be23a822e806b016c20587ad0f5607bc660865d0cbe19f413e868f006a22d43ba40359dae3f7c3c88034916b1a2402d87ab0b9617442c5876f0eee00d43548ebb1da63b1422188f48d1f09f47b98fcd006202343fd8fb308874d5446f427d84fa3dcc1bbc4731f6509f623e84751edd022e1ce839706c2019413e8cc101163fe43d5844306ee38046f28e0f1be20cfc3b786650eee04f21bbc4430d1e0dda221c7ab1d923b5c75f8ebb293e1dd43b7856b0eee110c93291848d1f0cfc34788b51dee3e3a347c7ab109e21441999213247a02342b580310eea3e0a1bbc7ab1e263c1c7918f030ede19940188777121909f60328ff909d21a041bb8f131bca) (ReplayFast.packedGroup 6 0x330432f820504160824043808b0d4e23d447d93552426018c1508f2a81173cec7b98ec9022600c4258805926f9021e28686a100fa175435c85c309b2102c1d08397092621ec22987a3010e022c0b9817f03be214c06a8f80811705fc04d40879eae3d347af80eb1ea5016e01486b9006e00b4015800104623d3c7c7805b1e5d018e0189046805300dc016802b000208c40f78063005219fc0428f4f1e5e3e6c089929f17ed00a60318037005a000411880290cf23d6c79f805b80b6256a014c063006e00b401580010f5a1ea40f780851e9e3e6c7b28bf700621aac47a8e2f26aa205c25380291f2502163d687ab081651ca031c02b00021eb43d581ef1f1e3f1c20586a1010900de016802b000208c403287ad0f5607bc3408cc1006e018c7c78fc70816021633c865c80c70004118802b005a1a04660806503de00dc28687ad0f560e3c1cb8685010a044c04386790cba102c7a7848d00c5021e7ad807f1fad0216015800104621eb42ea83a30b96170c0f78f2f1e923cfc20586790e3100de2ea850d0b861ae426c86810f5a1eac04284b1006e377432e840b091a297a042cf4d1ee63cac7bf811300ff1e4402ed29f0d5900de2ea850d0b861ae426c86330c7200c42588d4511324d5447f88b911ea1b0c02e86ad006e3d7c3cd8fbe806f1c84391803680bb3cec0898518806f170c2e8855f1a3900b60158001046201943d687ab03de38046fa840b0d42330432e865f0cf219f4102820b1c0a37b470687910d5a23e488388f526aa37c403e86a11bfa19a42a1909b1bf2106c01b84a71ba613ac7048de90dc600b49c7936a805b0e841cb9119058500ae0008065005638046f68687005a37f43cd86ad11e6211c02e8df119821a7c707856d08790176032802b1bfa00b47008ded0f3610ec2e185d10822123c02e867d1c1a157c2a187a71b350176032802b000210ec208848f005a08c40f78ded1c0237f43cd8de90f5a1eac1c7839707fe0fdc51b8d6d1f6a1972016c0650b5600ae016813d000208c40168f3b1eae01740428cc10d3e3f4404388ab100602340158e3f1f6601fc047853b02264e342658fa6810f02146608681272502160428001046200b479d8f5700ba3dcc018808d0ff21ffc4239107010e4e647e5408780ba1eac34d8441087e1a442b58fd1271e1dd2042c001005a01743bb80870d021a446608fd11ee60214018856b279a0232043c777000200b47ab805d010e19f433f8fcd1ee61dfc0188090810f1ddc000802d1eae01740438f730062022c7e6877f01233f44042856b1fb5022e01887ad0f561ea49148747040214ec04687fb26aa488420e8fc7094e1b82043c0011eae330434f84c71fa100b60008469005a330434f808b010e44d2045c001005a330434f84690d0e01747b0887d120500b6016846900ba2422016c08b1efe11a4343805d088222ac454880311f6023400493ed005a38ac7bb8e910652065a045c4690d0e017493e93f0810b1eac34f876c80b7044c94f40358cca11d49bd402985061b82000c065006a022c000808504823c4c01487a50b9602440f785c30f5a17541d181111ee6102438c8f8f027a04447b98cc10d2e3f2c2e5809103de170c3d685d50746102438c8f8f0eca345402d81c1024e39dc0398125224507069e58ea08223024403284110062081c0e08fb327461fec9aa82171f8e19ac08893a91dd63a8210bc7ad0f5209ec3708eeb094e410475041c180ca1044103803101221eb42ea838f0b96170c3d4839d03de07047e3827b0df61b8437f8fcb1f4e136c8ed8049032e39dc1978073014a049453f420788aa21eca4b41c19f9a19bc048838f073a04440e0818d065d070635c8fcd082217542e185d1042201340248ea10ace38fc27083190a9212dc68e41118062016c13c8e3f096e4e7c6a240918cfa1e9a014c0850002022c01a87ad0f5607bc0148cc11ee61004048840b0cba197c33c867d040a3f1c7e681110b0a1db2088cf1303d20e5c3d4839d06c63f44349834121e61dfc387910f1ac631cc35d863e812300040148cc11e2601947c7949702221eac3b6876f0ad60cd40484029810a00047898065048200d4088869d0d2e3e3c7e580290ee20cd48fb813d88ce3eca014c56b1f66119c8118127005200c4015802d1cee3dcc71f8ea100e609e448591628223000478980650482022c1cb839d06c63f44176829a8137340469b8d0706de35b2048d1f521b5021600080651c01018e1ff89a48003022c01a8065072e0e7403180851bca37c43448665013637d4048800100c2375c08883631c1e1e241a086a500ca383c33286890f561ea447a88f326aa4c744888217052200cc2b5875f1bfa1c3c238828f1c1a10846ed867d0885044620580650f5a17543d583a30b96170c0f785850d3a21ec38c876d08aa13b433c8777268e37e42588e048123019404d8df50d121eac08888f3263a02449da8e0f066a2252088c065112e37f204dd49908b601a49f7408584fa021423486ad010f11a402e93ee810b09f403180650482022c01a81ef010e3c0c02d8689010a43cc98e88f31dce11ec7b488a50dfe3dda042cf650f563e0c04285850d3a21ec32f877508aa0cd409e408784fa11d485d808b04fa021c23a86650222484c47d949101350446045827d010e044404dcf1f11be3c3a043c4750cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2494980d307ee14a402c41c18d2a23c44268869052a07fa0b5c4092566022c327801f046a08cc949926724020fdc07580ef1082210c434910705a60a449b5833503260dd418a9164822302fc03481250116193c00f84090d0e116c87e92b50cc204448f2820902d6486c11a9273249e0704105829126d60cd41fb87970d4a23e4883837883831024092845b011602fc87e8069256a04448f2927310820702105c86907ee0b4a0b5c08b0812082c92788f110964e240b588188417102437e82e905c64adc15189dc8413049422d8409011602fc87e8069256a04448f2840b002e009412982652926081e28f80d2822319843438237046649cc927921b022223c20b5c03902d504fe34a8017081a103c012825304ca423406984cf0bb213bc97986b105464f5413b40bf8a3e01a4092808b081204fc1038209046e02fc959907f23ca4ad493986870cce07f43cb91fc817f049422d908d24024bc413280be841301a48eb420780d2049a09fc08b2422049e17491d680d3022c00b8025024e01a426880d322e204f437f86f904a60a0c09f84f11c7104fe0928409040e1a1c22d90fd249e479495b813f0532199c35288f710d20b4c1fb9272840f4acc93392f32402446c0778299108221a40ffc2d307ee4a4a034c51f00d107ee0c8808a838320540b5c193229901a6092808b0caa193c323801f0812009437f86f902d6499c84692b325e64a4c1fb80690dc2094ca479239046648047ec883d10824edc43491c705a6446c14880ff067606440c981bf066a46a48b28067224901a6092868d01161b5c0e0825f240208cc91c8069052e0b5c05d80b7147a077c4d541c1928227c44f380b903be262a0b5c12508161024343845b2926493c95b81c10dae10249278647002e49cc1fb879702d61e9c39c821123fe47920e0c409024a116c04586550c8e1b84129813f24e60fdc0c88193231a453428491e50466486c14b88651ded05ae4bd8a7914a202e40ef89b8827f10243cb9272827b102c20484851f65049e205840905090496045840b024a488c93f823524aa08cc8f592cb07ee1e5c284812682773bdc98f8814824f064c8aa412588161024951808b25961a24332927f0322465477b8111a63a23cc3cb86a481d7480413092f0817f12dc4f840b5816a4aa422d92dc816b118422b92b280b301643e6837a8117022c204840b0123513c233847d08e64a92047c737011d022e20480910116026e22c84652025022e205840901150246205840928a1023e204840f23dd023617f8a8f0b2a2a0a045d00d010f11c480c407f881a103c03f40858c2e202203fc62f0c5a1762032c065201a117c807406588d6116480a4063877a305202ec0b92151016e2058409013a123a02cc973000a28aa01bc03f1c9d00d629690b3260900ce18a803903fe002c33692a518224b42016c3f725960c5401c8121006600b42699087108a097c0fd4033824200e49e9816b027e4a9496a853b008a490a016c02d04a60984908803189a24b42016c03f062a00e44878841108623fc9ad9107027600b40d2913122164b4c25384cb09a24a9496886730d8900b619a837480571a7446e40298eca161a004c7c91b51001e39f87a680030194000800700121a84660802900560ddc700402b88ea11c46fe40299be23dcc23e8f6e8013001c01580651bea1ba47c74007805600b40048f4f1f1e001c014867d00fe3e6a014c0070066000401580091f1e08c40168029072a3e5a014c7ad0f5643547978f4f071e0e5c1ff83f712a9001e004802b000208c40168f8f1e9e00cc03287ab0f5200a40038adb00621ab447a88fb26aa484c01a80590a763afc3a7818d1f36152474a40318f561ea43bb879124523e6a003c009005600b400082311e5e04347178049020e39ac0198f8f0cca00c4108916322320c240d281b1094e3a546a2889b113e4d6c401813b000e08ba014c009005600b400082311e5e04347178049020e39ac0198f8f0cca3d3c018867d040a3e6c88c8791094e22dc356400980660024014802d000208c40f780850cf219f4102820b00b600da02cc059045d016e02d8f3b1f4e041c347405b806217542e1805b021a041c02e84d91c6a4464737405d80c601742768e6280c713b473f405d80621e4435688f526aa09cc46f84a71c764464739405b9e4e3d143c886ad1e6e4e5c47a4037800200b40f780850cfa00cc01b80311f9a3ecc05f909a806f00c401b8f5f1ea61e3c85d909a806f023c90988fb016a1ab2019c009005200b40158001046207bc7b28f691e9a3dcc79580850cfa3dfc3c886ad11f6484c047810709da399a004c029005a00ac00082310b960e742e881ef0cfe33040428221044a089c34f8f4f1f1e3cbc7c38f9f0f12161c35688fb2426023c00481071c5e39ac2659237014a00cc0969394805300b40158001046207bc014867d010a3d3c7c78f2f022600dc7b28cc10d3e3e7c3c4805c806f07bc00080290cfa021401580371f263e3c1188f2f005a044c3d687a900b6129c25986e1050638ba02dc665006202fc6a24037800200ac0f780290cfa0214118850d00ca1eb42ea87ab0b861ae401b84d9091a3d942588a5f21aa1c1201bc02d000208c401581ef005219f40428f2f02263e3c6608681253e4fb2014c02d000208c403281ef006e00a402d86a1010a) (ReplayFast.packedGroup 6 0x423c25992b4802f00f409f87d1002d00b61f7817723bd005e00b805b006600b451b4033810a005c019825f287d016e139805b011d09ce042801704e600ca047c017133e29042f4803d027e106c01983f70c16079413d8a450b2618ac47188271c820dec7d48a1c80b700f409f80170066023c20d402587ce477a00bc395002e009452c401f85da433200bc1df05da00f400b805b06ed005e00f864f002e10241f3936b007a0fac1398e0b0c9e195432c8647014204fc012840b081a142c303828488130e541cec3c307fd0e5602d839c85c3066c1f28dd0802f0b8401e813f0c8e005c60a83c3077a0844121809d07290e7601e8377872a04fa150c3a106ed00960128085807a04fa012c025073a1f4415040258de6077c1ce80251c6600b44ae4025810a009400b80d10f9210741ce840b003e076c07f891b0812082450c8a7d137e276405c80e5205910261ce840b03b6182c042840909120a1220ec39d010a38cc4b185130a2a297a1fbc3f70a2628f2207c2ed0e150e761ce8523005a103a20dc7d10f9a2942207c7d1146d0fde3e88954873b1bf437c8085002e00941ce81df07861bcc29180d107fe0e4c1f5828b0c160a121cec5230729021628f8e33010a0e5601687c914d500ce3e8803286f7267c4f3889314790dde000828684c70edc13181ac86eb1fd40e54329877a0ffa192c59305ff521c72042dd87ba0b660b3909c84bf0f3c7ac825e85af1c7c13c42d38c560a8e45988e48543102c204802d091228da14dc8130c550a160168284852f20c4315411b87c2046a147d3151d790a164ae89eb14be272c3988a0684fb1b549fc427b8816103c09d4279879a1b5c3db4277879a4b62139c42b123902162ff808484bf005c0128603079e4fe436b80d325ad08be72088c10a9d089e0e48217a6de3902105c5fb04131b5ca06420787d20f0c19241ff879e06f20fdc5ff1d6907061e4832e831f41b47f2845d20dd05ae178836f0eb20d3209fc02d00b629a209dc61b277504962fd8560816b0bf41f38360811b1cfc6f1408b8a464222042c40d0812346203fc2dd26a101662908488807b1494205840d0c2e140c042801f004a0774a2d40358e9e1e9a018c6150b1100b601a803100b200b42328459011610242078025007a02340ef807f0b3226c40c9896b26c629c48b880b9210101fe02c803d005a119422c808b08122a3c2b78191231d00f6205840f03f651da018c031006b149405a4031824a016401a8a4a805b049402c808b0816102401692a5006208dc11a813b23c2485c3cd85092292063c8c48ef7067e4f7201ac59f0b4a290401a8a50806300b42058409006247840458059024a4a9409d879b0a1204fa018c409081600b40458059016a0a149528f65081e0094119813b242e1e6c344803120f600f403f81910326077c8c4914922e246949b1856b011900f609280b50812102c142802d1eca294401e807f149500f609280590b3e290401ac08f00671f2452b40318812102c01692a50116016409280b5050a08cc90b868902763d94018807f0322064c5259189229216648d240318812102c01680b5254a022c02c8285002e492c119921702761e6c70c90f90d123d94323803100fe06440c981db2312452401991a504221664002403180b225ec0f189730b3e259c04787c9130100b6205805908e200b48f6805908e202d4092808b0c8e005c11982370062084401a851f13ce25542058017004a28f406980bb210d00d62059257244a4a040ed803507d2077c0c88919232e15cc843833f1332253c05b89e0806b102c00f8017004a03fc8848295128a040c10390868063102c02c847124ae48940458f8f08120a1405a840f0062076c0199109052a00d403f819128ee284c2cc8a0c806b0fa484f4033803e009407f84f307d24cfa018c40b00b211c49408f8f08120a1405a8125011601fc0c881931496465c2cc85a5067e291401a93c3145d00b6205805908e2022c9408033244a005c05a823524ae19cc012802d007a094c130803101a500f62058471250203bc421935b081606440c9919722ae0c549e9402d8816022c22a823524ae02d4092908704be46e4420886905b2102c11a9257020644240c88193232e00b48ab4033842600f433981f700b20494045840b0066210c4229107113a05ac211823b094e102c02c8471002e00940e092d1096e421c17480d283831bfc05a416b88e2168c2a2837922ae0cfc0c791968067102c02c8471016a022c019819322ad04fe0c99148824b02d402c808b024a04ea09ec66d292900d602c840b08122a6c548859f006a2a1a09dc4090276116423292748277102c204928108e249ba092c40b08121e641fb81250276495c238924a8277102c11b8235027611c48f692250322064c8cb9157067e00cc18a90fe8277102c20491e1254a485c0c88193231204ec8a44125881211642329251046a064490e918f03261a542b791a5229d02d602c840b016a1164238846b258902d602c840b081202d49528477254102d6232845f25550166204812500b202d2088c5f501d7185431840bf8322467a034c26101dd01660888069017e446c0b5923925e204f4204840b050a0494045805924ce08dc37e82e905c6480497982a3027e277202cc69525e2191c00b802511e2213c88381c104a603ac1318211211a)) (q (ReplayFast.packedGroup 6 0x7d64a881f103ea251c1b68373129625dc2e6864f03c90fae067895112860f542e589370562432c4af42bd87e20faa15cc7d10cd1071e1028aa2838b14b430c8029889a00a2094c6f305c61c0c17187a50de61d849d0812905723d2c2b987a70a4a1ae400187651e5218640e281c70bfa139215cc52d086e50cc24741c78cea0e8415e83e903c9071629686190b0a06342858f750ac2128446e946882530b8c9d087a50ed21d943b087531e521bcc296861901b6475c3d38f4b0e121ae41cf841b099e1c7c268873f0ae6149427684e7000640ec2ec930504260ae42ed85fd02c204a478a83a7038a1c643e48b2315b22c4c17881c68e331c6441389210f621cc45cf8bab05e22dc40e3c60d038e20d443a83e506a51cc61a788e9192d1c66419887327021f2460d83df18361cc460741c58e3220cc43981c5182e302c1ef873185e20d4a0e2c3e503891c6641389210f6232a45ee88931b751c3e2ff87bc8d671c24359870a86b70b8c021c241008608ea1aac35b06aa0e9237ec12100be1f7219ec303281d09863208434827b04f4130833c81af035c45346f78ec60c141b246ed8a5e4dfa374c2df26691b0e1e7946483731da47d240478372011a263c3ed098d19662fc86588133000404c457187ba15c2047c08f0d85026e233809a8d8b198436246838d062292353c2eb0d4d03ae2f880ea8d9b17c413a46338bf618ca0c1c61b03050e861c983a085430e3c15046c98d9a380a361c0011dd91aee0008edc8d630edc82441af876e06ba16ac89105a90e061c08e4681ef0f6c07b46ab8c324752263cfc1098d08ae1f6822a891f18642474017890a005a354c37d205d1a9e1e6903e887f194421f46a58772381a351c3db1d8110f61f3932287430e8421e469b8f524c3a34ac0db04bb186412e4679829e175a31fc2491bed14e6166868087d71ea4966428d8b2642720f7c3d71c3637aa0d9c0b90d01033e06783cd03e607bc36b828d27f2112a067c01500460fac06980cf03663d621f5d0cb0a72064c9d08081059218e433c81ff0c7e0fac08e869514e6145404e8a5a8d2b144c288809d14c90fae31f8639101e209c34a83eb144e277c47489928d2b29cc4d389ed0bc651821f5c811111e203c41386390d1e261c34a83eb13651a560f881f503ca266c2e6905713290fae1e183eb182a260c4c686918c1a1cc2347c3b3069d19e60fa81ef279118fe33c863e8d1b02eca0a46878bea4d5c37f93d08d0b4f9432743eb833e1ea41f546818a9e03943fa466f86562a7a336d40b0c610cae33781dd03e20cac327856903de228c340866d27420eb40cc87cb13aa2a2451989fd12fa1ff417188270fee285444680e505a91a060f88ece8cf302dc05c89ec8ce749046ec43618a5608ba195c66d0cde1f2c0f7864f11460eb40f881f515262a2430783d90bd207744ea86730cf20cac1c383c506c227f40b081c91066209ca10897c86570f6432783ad03ea07bc195812f0356209498a892b03961f1406d86e30ee519e6328865b0eea1e92339c60f03e207d40f787530eba28cc1b3836302c20e1c0e4832b106604bc61542598332222c4468881104e0964a30466f8f9e1f2c552466d8f9626ea2b8c1670ae119ae2ff913c8cd31f245294667816e069a332c7cf12ed198e30a84868cbb1e6483141ff8c0607fa32cc5271c250fae1f583c3266d19562f88636869b1d741a6464f8c72192432d86170a4a18c42f880348c8f0bc47bc463f930e02ec4d3444b802a008c067842b089518e62fa86378a4a4f422b4c17f0ad118ce39b93188c5b1f9c43345d5859e46da2e5c19d0f520f3c99b45ab86da4cca20ec36d26350436755947b1fc23fbc086902c857b0b0c20e82bc80cb0244032911c8b1f026c8064587800a2d5a2b9c0010f5a1eac11d93a1044209ea00cc019001e034202ac619088a01522b8c597214902360468821114515be17e832e8adb179c44141418c0605040de45538b46104c2f285528acf10442a8455fa78a22122aec87f06f1060e29a81830b150c4618892e68a9f183475e4543816e21e44744521888a51da1aec5930a5618ac1ae854e81eb092406080f5281114662fa82758a424f42117c5e9027208ba04cc27505020e9204ac099012a009a284c69726ae1acc14244f3822a4c240d642fb82460ce417d881d02d913c6371882289df18349ec862a849b012c70b84390cf61ef200bc017049913a600b8f2c89c7005c9de44db802e395a269c017269d134600b8a4687fb005c1fe44cf802e4bea265c01725f9131e00b8eda8457005c11544c3802e283a0bac01702e9123e00b8c86890b005c5de4443802e3e4207dc01701f5110600b8e70887f005c37b443d802e39a2211c017152d108600b883e883b005c7a1441b802e4f5a206c0170dd9102e00b8dd48813005c68a4187802e061a0a9c01702a50fde00b942e873f005ca134395802e1b221bdc01728490dde00b90f4856b005c2614285802e1f7a13dc0170cb9009e00b802684e70114038848308a6163c06b843484bf32c462f82cd160d08a60228432827f1eac2e187a90ba21d243a5867b0ac1023e7a983171f7d0216320876c80eb005c1f6824905fa47e475681a3073e0ad401380750451016e1cc838b065500f63e687d11aed00ce019803d211212c483f403d896a12dc9544033a5be) (q (ReplayFast.packedGroup 6 0x26b42ef89a90bc226f43ec947f136d07ce08081f30aee0b4c4b8847f0986077c0ea8a4913a200141eb8a290806222ca0f8a9906e620147c489f6880704041e784031186132c126447f820229d42f2810103aa27440cd847e8bcb180c2008405115e22ec2f28669215613022f2c1010802101c097814f0a9a2a02169c1f305a6077c3e88a3a85a707cc2f286090aee144c2ef82d3029e013c2008407080a18ac7b590c885a7177c200840505a607fa2f2c7d103be254a2bbc57703be1d1c3b686090bca1f5c51d8513080e10140ea862b138a23843acc19b11091d1e0ef857702020372334c101016202ec0de83cb13ed15de0808401080e25fc53d8aa10a2618242ef8577025e053c9f98a8a8aef040455085df0c12144c200840708061014334862b11c2238c46188b126ca12ec3a980bb13fe0f2c0de85fd03aa2a2c2bb89d68cd3040455085df0c12144c200840505a5179608085e10bd629d2261c10109862a042f28a74898717742ef8a6c83e709f43a3860903e6077c334875909861db63eb89528987066c20284070bc2220c47181df0fae18ac2868515098628d23acc7470bef077c2fb46698cd2077c3ac874683e71d1c0f9866903be1d660ea87d7138919a60ea89d683e71d1c0f98a8b0bba066c30485770ea610ba2bbc19b0bba18242008407080a10bc44288bb0a961c7c3bc87a3154d07ce0cd86090bc207cc217816102ce1d4c2bb87d703be28fc3348a1a8aef066c20284070bc216ec41d81df0fae254c516854f0aed1d1e0808aa10202077c06e46c385a20282334c401080e10142f387270c5919962008407080a177433446498c924dfa32dc2a30975193e3e4897e8c9314c41f8424d93822a6206ec7cb1491013e1e78603049a07fc02780dd087219dc36142d381620b4c25d45f78fa229522bbd169140511fe20384050c1e2212217c40708061d1a13ac60f03e5040608081e311ce28ec0808275146a19240ee8953138a144430985ed075f10042038405033202e432d41f3880e100c2bb41a18936241429681a3034207cc0be844f260907ce0a98027085e1582080c66511ce07cc13a8a5d12c229bc31b85db0bea17dc2f88a7b135229b42ca810103ba2732080c199075e10042038403080a0f5c308864f110e221444188ad104a20cc23f853d0202072a332c1f30c2a1f2c243863914f507ce29281f30be24f420f9c1dd03e6273c33281e113591996309819b080e10142f68885104a224c4f993b90f962a2a0f9c1f30bca101c20287590336184c44288831066209433284cd01b6184c7aa8ebd131e1d7e37987728ccb19943e5897e8eb309d44c289c900ba24ea3a3c4cf270d0176288805c8e6f184c4424669a2f2153213ac66904ea14640ee89d68e5317d431847198e4a08ba334c7cb0cd11a1e4138e6c8d0b1ae4380466f8b7e51da2bbc4cf118a15da334c27503c619a20c3c4a30912124402281868cd307744e2405d880210147aa85ed00b909d628c82748ccb101c20286650bda221441293b9112624fa332c1e11271196e94184ba8caf066c20384050b7620ec0e446518c261f1213ac2750f9619440f1864912a6179c0cd8407080a184c44288250fca239c51d46518d9a078c51f427583c2078c4bf89bd14aa066c20384050c2609d42dd882f1eaa239c53d464f8336101c20285bb107620bc0e581050359127e24f815284eb176c13a464983c2078c4ce462da412234a2e7c61b2609172e1de90d68b0f0ba42b9c205048514fe72a87d11caa1f243e68d8c8a130bf444482c723bd13c63ea858689cb001459644e3800a2d6226dc3d9048e0eac31644d3a72236ea0e0c2fd0381134616f837b0e05133e20284071105132e2d985b10eaa15d2261c4250bf2053c93480cf0a7e14c42978285018600547ca448f8a4e124a242cda10b3e36fa225c7d118a1110e9068d311b861c9c6e7407f8db201fa04ac6170a3a1ca2030c29500c2085200ac0150129110600a850880eb005403a402b802a00aa00bc015002d108e00a84e288430054269441b802a134203dc01500f50ff600a83fc881b0054267440b802a132a115c0150455102600a84c282eb00540ba43fb802a12121fbc015088503ee00a80fa87e3005422043eb802a108a1cfc01508410e5600a841a86f70054206432b802a102a163c01508110ae600a8bba830f00540c34153802a054a15ac01507ed0aa600a839e850b00541ca427b802a0dea0fac015056907c600a828483df005413d4027802a009a067c6590b9e01e200ac015274102861d481ee803b02f474f8892802b007437982e5002a033c3b98015003a0b9405080cf03ea0b7c4f189510de607c44e180db099a20cc4138dd903c2266a0fac01d05ca00540fa80ce83e717dc31b41f183e207cc1f882c68143007400a82e501410076174801c819f0ae48ba401d85da005400e80a194a60ae454f81e10cdd007600e801505920ae478880cf03ea278c0ee83e3048e195c32886490cb602844e180e51c5a20cc41b885710c21a9415484f1147107d60f0832a819f1f2c500401d802a25f400e87cb12a1007600a897d0f920072011c6b91c410056067801507f62544332801507f6033c342896f0fa2254200ec1e312dd005616482e305da172c22580cf05d224f41f587a9002a07cc00e802303ea0f2426d868709fd) (ReplayFast.packedGroup 6 0xb449d544cf8fa2361a260c6d90b6912e63e687c91b990ebe5f582cd17f10ab6301820884c7098c9734123855a2d5431c8122855b1f2c59581e302472d443e88b2b03b612e455d82ad16aa2d443e88b2b0f9a2d4c98b8b490786048c5738fa905d61b5c13c8b0d26420ffc38f83b3075e04e458e839310520bc4143886f21b9048e56983e509722aec0cc8b510fa22cac1568b5528c62d041e187cd16a60edc05e8893104a20ac98a88590e8a13340918c1515f5048e02e805f12d2091c073888105de048c2608b0d05e22c740b69321103a0b240db81f904cd13061e185a70e720cb635c832d03ee09ba25ccb510fa2077c59542ad8f922d42065c6d70c3a1ea40cf881b0bfe432c24d851f28561c5433d82ad01960fec00b93c1088e2002217d1bf11c5101e1bd82c2880b0fec38044018e3e4f821d7c6d704124fe42fd8abb1c822d2213ac2eb2199068633d843081bb1da4012405d81ba01742f18405080e0684267860b0332221445d842f105e09d425c946314ee100444989fb041209e42fd871f150a152c31483af0981133e3e6805c898301744b285a112f112e625c87c900b912e60d0869b00b909d602e87d1034201743e68a4e8343068402e827501ba101c20287c9285a10bc419882f0c9e23a44ff81db23e6275c2a78a1683430684417842f81ba01742f18199080e101430585ba834309d498b80dd0342518c536889313e63ea4510868f12c9068606e805d0bc61014203860b033222144578e4104ea4c5c2009463085e18a40d084c1075e12e435c85a7129113060f98a1e885f518c06e805d0bc61014203860b0332221445d942d11c61004315854b0e3e09e421789ef28422582217c05d01ba224c289893e84eb130406e805d0bc6066420384050c161f244428a55104a133c52185d9147e09d42bb842f0eba28b22ecc0dd0bf651fc13b8a3b112627922bbc0dd00ba178c20284070332221445d882508021994720854b025e286c38f81c0899f037402e85e3080a101c0cc8885104a133c06e805d0bc61d043198a1b025e4d12267ca3f1c8207cc50d44cb88361e7a261c305287913063e8805c83e739942d3873905521d943d041a183423eac51041a180ba164c7d58a228203431487086cf0d8e01fe3b2876103dd017602e810103e62a6403f8a4901ba06642008407080a1f2c55084c314ea17b44428825115e22ec0d08a290b4e3ea435c89f7017a13020d0c0dd0bda040426589f704ee09e42fd871f03422a02265c0dd0bda04042008405017a45b42608a810d724312261c10100fe29243e58aa100ba07cc54c80dd0332101c202947f0bfe1b545408eb50f6a17a4514871f110a130a02ec10103e62a6406e807f14920eb41ec86070c26183c4e88a8d1e5225c450882cf000a28a43e58aa105a629d47aa805d104e299c446844507f24f0c1b68a3085a71ea40cf849b0db6147c86585ff0daa3d642ec84d9070e14cc29a804b02eb0fec0ba41f3820207cc03fc10101ba25c403f85ef154217b4a318a7480ff04041698405080e040406e819909962214412800514520ecc0d680b10d1e29d4a1089f70b7620ec716807f1421132e080861305a5130e45d81a088ff0e2c72e440385e20dbc9a642d383b627420d0c0dd0802101c09c8550828f17e40d040dd8202051c4da8577028e040406e84ca83e71f3c52440dd8202051c0f98aa101ba04040a381df136907ce0a38101136a09f40f984c3028e040453a82d313a22a044da84030336101c202873688074fe435c88c90e3e10042038405115e22ec2608551016204bc0ff42d38202051c0ea89b483e704040a389b503be29242678101028e507c4da4147828e189c0f9414788fe051c3e689b6828f07cc311847f080e101416989bd0cd226b42cf8593134626bc2228403278626744cb81db130a066c1ee88830cae20cc0b08523099a036c0a3466988fe4c5c3e8899c8bef1094247447f83e611fc2fb87d10cd117de0f9847f0bee077c3e88a3f0b3e28d22fbc47f0f9217dc222875984fa148c02784888193030c06480268e8f113ca3b447f88fe1f24a0f85f688ff1f2423f869b8f9a2a9a23fc1f308fe1f343058401080e101434d8a770bbe1f4431493f9149e1ae40eb84b913a61d64457447f88fe077c3e88a4e88ff077c2cd847e8cd3077c13a4427888e0a1213aca430b2628fa126d2ff0912109c1fd41f3849a1f24126827503e619a43e681df148629543168a4e8cd31f44126c24d04e918b615a85e58eca1e922bbc1df1491093608081df1492133c2bb810103be29241e7824c8aef04040ef8a4903aa2744309819b0802101c2028a810f962a84464871f04fa130c316424d82021f3c12644cf8f962a82265c7cf153111fe3ec8a4284eb100c4ce8939020226d416989bd04ea26a428985df0802101c1e1860b0f9a26dc98b89ad0996152c38f847f0f6d132e0809341136911fe16989bd020226d430582751352144c2ef8401080e101435c86d70972262406a88af017638dc44242d382021f244da42758806518c4ce41f383e611fc4ce827503b6261213ac1f308fe26741698101136a18240cd8275085e133c0b081670ea620cc4cb83e706ca0e24866893905ca3a8c4c7447f83e6100e08087d113690b4e0f98101136a17844de82d3133a177ca3189a885a707cc08089b50bba)))) (q (q (ReplayFast.packedGroup 6 0x1f443e48b3080431c543cb84b900a608242fd85c10b7a16fc17586d70a1610ac26783c30f52048c866936907260a1c14582010406006406880210376062c32784851aa2347c6da84031b5512162bb87cd032a027424245778a2615dc305862a8f2f12e413c80530f233f1439583fb14b11c560ed80528c9f1f345eb457791c6209c34787908a17077c029449fa50e1e5c96e43fd843a481a029c4b90c72014a035c3cd1381014e25c805300d609f40f2406b80a612e4025c6d50bfe0d4428f90390096067c30e80cb04fa458c07887b480a7014c6d9806b07fa0792204c6d704f23f1439584d087fb014c5ea8123000a34ac6c184b907b20ff467a8e4b0fe232840bb82d105620db46ad43fd9eaa209c44680051a561f3c6e483d910562044412885d017206641d482cf07f20db46ad83ef236605dc06d86f7023204541c0850d0a2202044408d9f0922091c3d3844719421cd400b406b80a636cc6c18123000a34ac25c81d518863e2465082d1017601ac67a86f308120ff43e78dc887fb014c6d98123194202ec6c182d109720ad49fc86b907f910261eb83a910aa215c98a888d099a0fe406d836d283a356a1fec26b03ee03f61718221047501ae7c48ca1048e0b449fc86b900d62a54716405380a612e47ac838d074e17fc36a87b504fa10ac091851f06a240e4058804b22c603c430e80fd05c63db207ec7d11766308c66985e3035a4dbc2a740f189361c5420440538fa2127c0f28123097235cc24f8bb30c16144c26787cd1b0a193c63e88e9104e238c315882b1166216406a80b90c3a15dc3f880fd0de6218c0c6819107fa1ef435c84bf00a6125416485070a1603c429188a68f7b169c8628d0d1af604e42cf90370a4635a2029c4bd04d610440fb80528aef31f44748825076e0664669857707c6091c48385431102036c35c85a71a1a0bc48d98d3c8c9f144c1e686d704f23ea47e289c10e5634346bd868f104e238c315859f07f628246b4449f8fa2127a151c5df0b3e104c31582a30979127e25c860304ee048c6b98c7d0a2602ec0ea8c230d22334c30685df0de61f346c2941f056a35ec32788af11624c5447184cd0c56036c2cf8fe31ad1033e73a8659019e51d424f47a38b423262364c6c903dd1e463e68d2c8c9f507c15a93f91af61ae425e84131ad2111c3ac433390ae0ea41ea8247061e4bb20b6c0c7004d00360b683330019133e2f185df178912e609187910c9e133c25c8ca50f460b241668cf907d2077c5ec88e9104a4c5440c44b98c9e133c091879123e60b2425c87a383c6372a25cccf903b6311c1df854f1066209c25c81df219a0ffc5ec85e30f4636dc36c851b206202c410081ad076634ba3d1c68f1daa34ba267c64f0f220b240918d87059e33e43d184ce8c9f1e4409187bd0fea078c164857710361f2c327481b8c0e47a43d387a50e7a0cac1bd87090a521b8448082510eea20561f694048c0f47a43d386070f491f8e34f87748aef15dc3f147f58f7a078c3fa421f843e024c12047f58f220b243de87a302461e443fa87c71b0a0b3c67b47f582461e4416487bd0f4e1c7c3d291e903c21fd440a8697072a149438548158e121c0c29486b909f602e43e58d7290131e9476a87a723d2464c76347f597660b3c5c747bd8f921e4416487bd02461fd440483e91942077c5ea8c1503b60e2c6ec8a0b188520263e48ca1059a33d23fac7bd02460efc40487c917aa1fd460a8cf48feb076c6218e2d000a20cc69588270d1e1fd46d948139fa61c22404c1df0f7b1f2c3de47e398aa0b3c63e47918f22078c40487918f221f8c65281231b96133c40a8bd911d2209498a881307d20b9440cc1db212e311a40bd0930585204e6528bd911d2209498a8cf90a9e204a40ac1df099d204e0ed8c468fc71f8c0f187e310131e440918d87102633e40f08bd903ba311c4048f55104a4c5437984cd01b61dca409c1dd188e38b4419882703c22f647aa880991ce36da3f1c4cf077e30543f14803876606b23f1c4cf05d60efc3c88dcb024633e40ed8c4703be0ffc5ec8393036636dc36c84c10516368c05885150d0106ce28981b2899f1e442678dca8f231e440f187910fc61ffe29286f318591fee06d86de8fc71f2c3c881230fc62ecc66988e71ae607743f290b118451f8e0f087918f96048c3f187bd0f9247cc65081df17aa3764412931505ca0fa460a838b03b6310c79284cc8f131e243c847e38fc61ef409187c919ea076c62187f51942077c5ea90b11bb11fe617882e08feb0efc36c82eb03be0ffc5ea83930eff0a2c3bf8e2c8a130ba49294423878a067c17e817707de46cc78284230a111fb675e87eba6de23a23f1c7bd03b6077c09187c919ea36cc5ea8c430fbf42c43f247dd8fba02ec05c8b7e8fbb324405b8bc48f7b1f246c147a38de6149438446fd8f2a20f202ec05d0df90aae02e82aa801b0174006479580ba1f723c8c05d11a91e2602e87ea836f01740db47818db23db23bfc6871065130617584c08ef30efc13a476d8bce1c9c97347378176091c166826c8d4b0b3412386a48d371cbc39e83fa8cd34c2c29e4665899a045e7fd81168caf1fd4266464f8f8e361231fd0bd0a6203ea01bc03701a6446494646338822152a313c2df0c7d188e3a5926a8c0f40ec34f821d0ee9176608e8299022d16ee289862a8aef) (q (ReplayFast.packedGroup 6 0x14b436e435d8c120d72484c2ed1c150ff61f683fc843f0b8c10f48af85d2469a2e5c3e70b951bb63d586ec8dbf0ea4457402180520082261c763098509661db825885ab0eac16a4141879e05021aec5dd06b901b630b86de807300e40364543876e150a03ac3c500e9241e2f1862a920715645cc484d8dde1d94226920e8f7300a4571450387ca140a2c8c6191099140e2228619262a24ac0e581c901b605847a3917f0dc63cd42c841878c361114281818702ad09ee1e4827b0f7123f63e48d428833178c2ef8b8a82b31da40ac44178832105c3c448fb8f92336247ac2f1218523c61e487430f6d01fe367807e809b1f345db40498422013402481fe808300fc02048d58c3223ac94e48b7a7b622bc8cd413b9b8206b2014c13b077e3054014488f84660652057ce0b013a214c2484029805202ba424c61910a62354a3b48098f922cf2014c02902760bac3bc81c5111e0cec37588b6815f04ec014820b015e1212014c13b05d60efc01483ff0726202436b8848805302bc09d860b05d62024156842b0dae00a48b994590f9a2d3455f8b110b9e2cea404c0af090a04ec1df82eb219a202246dc77b25e92356429942891a31eb47c64831a88e4c5ca0846f9958e3904554406f80de064446840af827647cc05745a58f9a2e4a004c7cd00110b9e2fc842d0ac103468758109200d02be057813b05ce396a057c6190276077c1df88d5219a02bc46d861f26d20e441c983970b4a034437c45a58276077c0ed861f26d20f441c9861911aa02bc46d83bf01b64264996828b015a1b5ca0b82030c1a072c4199315104e23842d2862b0a2614546ca87d309a516963e694170f9234d42d28dbd0172200a37cc13b26d20efc46a90cd015e20c4a1c86f926ce23760be87469063235412040d18322064c049809d012e503c3de88d1004e1134251940914c6142400b92910a66162c86882790aca034237cc619287244549d944f58f9233fa141c8dd0b1902be05788db027623541df90cd226213f41208191050502be09d83bf11aa433405742838b1a20c4a3b40af8c32235409d83bf07fe469c1c883930dde0cec10283fb0a661be40c981910126503c2c4802709d613d405782830e151be637781df04824dac00c88f10df20432479c7c91b7923c61df828b07264da208bc54f01ca045a477d3570f6e17ec32640b3800602cc35c89c691db1c9462048eb8f5217ec48241258a5a049246fc6452679219687b9245020e402a14ad25f203a041c8894061852a0cfc432806091bb14cc3b741478c32051a302c1950e8e054a19ec445123506160c2833c81a31814068910527ed236e09d88d50f4a1e9c8f4840b0eca40c433e801691af1e9c469c48911a61242265c07f099522de3d288b70f4d2356175813a91a70114a3e48d190a644542c648c58f922ffa460c7c918650a5e30682970a9d00d68f48034917b1f2467948bb8f92339245bc67d00fd226e893807380e6113e227858c8bc3009c0b680ae860f17842ef8cec82b301fc1838f048277187c09d8991027600a40c5413b8c3e056409d842b0a7d04ee09d889b04ee40a413c873307f6005c2268f750dae049a09dc7d1113609dc2fd85bf0dae4fe40ac861f007a144c45b84450276079245bc7cd1a222edc6bf8d6d0c16173a457c3b507662ee244dc1590e9f187c29f4159805246ec0ac45cf8bc6167c17f4159913618643e885cf115622b40ac87c918522ee43478825262a1d142a7816119b20b7c37981290e9e1c0a0acc5cf02b21f442e787c91852182c45585df0a2636044578cd91c5a4c54470862b0b3e35bc45ac44510ab0274779415982b2215441d48af85be1bcc447c70308161e922e7c8af0a5a50c472581792346173c3b088530a12223a457ce4b1e1a0ba440448ad8f92344a455c7c91af122a623e8471201d229630f889f9e52079244ec5bf1bcd226e7728e650f4a22663b28016912f0ba43854895878a37ca448c4450b89223e0e2801691131bbc00b45a597be16945e048878a5a50c2441c5e10bc62ee243fc5e30bba2ec240cd3250eca206243ecd67175a390468346dd879a16fc29987b90dba4d5a15ec249057921ee24d851f0a0121a61ca82e90e091fd685a87f48053186413b8fc504f216fc3958029002d219e36b8fc504f21cac1fd82e90e0521560948619088a148c05692ff091210a41fd424d8a3e1864222824d1b1d210e3e48d8089431f246b741f58bf6128425181f502a6158a3fac843169903161f880c48c8f0db432340c58fea03140134851a45a0cfc943484f8796009c0b6814b037921368bf8590815b148c22280ac8aef15dc61f484984020ba49884847908e34446c687271afd211e8c38d130e42342a41dc83b129921162df90ee90872d6c3938b10907f1adc0f7483ba74a3b2a3fac7f5004d20c62999338894b02bc13884a500fd20be1ec83e32475208e1f8853524c651da40ec44d0eca16323a7c6d30816162c299874f0f39206e299858a903314b420d807f085a52223fac37723f51fc628a93fc808301040ff471d8a661c723ded36728ed1e5e0bf9168899f05f426745b79f9e247a0b6c0c102d912ee2db84ba8dbb1b743a647158f9a2dba310c52d0bf21882327c7c9185115de39387211819133e0b98026890b1f243e68b5a84071f243e68c4c815b02b40be85c48317) (ReplayFast.packedGroup 6 0x1f4466c40af85da02ba13ac02d092e140427a860d03be09d43a087cd15fe33c42c9859f19ee0084671842312c2209213ac1df0c1a0ef43a09463086e25143e68aff0a2618ac47088e3262a209c2118275004237ac66445018f9a2ff224bc7cd0fa2335a21bc5e30bba2e32017c02f0555109e1c8854085eb1f4447d402d805a1f4417a81db195d0bd60ed82f50f923eac66c4423972623a462c4417918e23a217ac7cd19ad00b601687d1082e00b417a87d10052076c4568d0d02ea182c36b806b085609e47c48fc510fe342c684871f0e562e5c2c9852b0a26241c471827f0a96104c1fd8a091a0d0bd601687d105ea105e0ed8b0485eb00b43e881d503b60bd21bec7cd18d10c9e3e68b9c85eb31745cb82cd11d205740cc85e3104a20a441386b902ea22b445f88e3218a182c68583271a1a164c2958907110a143428984951a1217fca1582f50f690c9e30588e9104e238c30e85e305a6342428994550c56036c2cf81871a0d08362cd856282eb1f34688416f8f921402021c23b008646f20aac7c91a3505463e48b9e82671f24635408d8d6a172a033d0a70b3616646b6402d8fa202340ed89150dda178c0cc861f0c160f8c0a88029078a0084016853f0f9a09e47ac8559149a1c7c01e8d7f26da144c295890706ba238447181331256230c442882704fe1f1431e93650932125c1a7854b0dce019c1be8711082d00b63a9802d12f5054630586ed0bc6187c29f895f07923d643a088e9059a057401e88270d72144c47187b726ae23c4a2a862b0e660fec06d93770a4610da046c1db0119031636c8896811b1f4437685e30c161f24062802908463ea404680531a86062c421875d0b2646ec45580b90a2618ac47088e311ca24ac461882710223dc431e8917064e1762062c0c51f56062a062c0c500a63eac6e08977048e23a405b82cd1056209c42c88e304ce07dc45188430b26241c2898515115635bc21387a6818b050c0bc8e6503e620746e089771dca07bc12388e9016e0b341fd882b02ba216435c82671cba07dc1c9805b02a20fda046c3c502aa05bc39f80c5061a3b8c106808d07220c04291817490a321448cf46ed83b61bb24e5c5930b362f42376c6ed03aa0132376c1d51f56252a372c5930b32359a324c2cd02b918ce28a862a884f147c397869b1002109c38045a186e2340a2b1c5931a5112a6377849b0dda0fec142842d0951150e2cd85a1179911461d582cb1df10bd638f863282bb091c2a140c58a3e18740cf8155114605bc39f85f902ba158c3768ee300020314324917f08a2005a14cc2f107b64bb48ad40e78c260f8412383b11126209498a892b11021d1426682ef05ea0bcc0b083650ea61f1437386e50532039a4e4c17122dd0c461da89210621271e06d8380938b27146b549439152250a4e2c7cb1b4d22a64e288a913392716235847708f2404a4d1d01d27d2119480a4943a022406a329c6750ca61b8234bc69703dd1e262fd82768b2f14ac2cb85748d7f0c0c0a2939c81cf091c1d889431346133435f81f901d2039c3c449c397b61f3c5da49bf8b4635aa4dec4931142090a12ac3b110da09543f3436b87ca4c5449584cd0e8a036c0b0941d1ffe0daa4ddc1671e0237aa498d2c112610cce4138333034d26e6a03918286d70fb41b54049879e180ca01804887071f3c698432d85de0e0c1e4832d0f6d0fae86283eb21c126de3a98161213926d69a988928e3314ac2cb871883d707ac0f6888093674dbc75e4941848e25024c0c9811bd526c6369870a845f1c9c11749af87f61c224d6c167290126ae35c89788a07184c281434d85e20d322d5c75d0b5526a614c87c4934f091c4d049a59c5a2a5435249a3817a44b444949a18bda02f40d782b089b70b2c1b682f109b5267e2f69452933b4aac96e84732039163ea3580910b1d266e2ca909c93332d146d78c950ffa2f224cbc69b0e01265664b9421168d264e3e48c38931f1f245e5498d8f9a30da4c5c513052d131e37984c693131ce42d386cf0d8e0b1c3cf48d3888e234a4c3c0db0de125263e48948930b1f246c349838f9a36124c0c83912663dc2280c7cd1a6901ee03d8500929b2ae44498ae4849f093c4a6497f8d524bb24becadf11262aca0e0c739038125eea2087551a810fae36786c7058d01d61f583a300e908f6908823c92f30b8c38149778fa21f24641497385c606024b8c1c5083525be33b867b290925ae299943c92d31f4456549678f922b624b2c7cd15ad258e3e68bee8de30b8c3788f7c92c3148c281495f8fa21f34640495da6de50824adc7c90f9a32aa4aac7d115bd254e3e48b1292a31f24591494f8f9a2baa4a6c3ed21ad18d655480bd15850dae10e836b0c69193e3e8864e92971f245dc49498f9a2f7a4a3c7c9158125163e68cea89eb1f3427a45918f9a2f22220c7cd19290cf622283e10396072406d81610a0a0cf422085909287224c05e887892830ee43608893017a209441584fb110221648be426f905613ec42c871f04de07dca33493f833220b4a10493d833250841db882c9277143c2898ae09273143c2898b3c926f143c2e7492d87c64d2a494c52306792476a0b93172869246e77283fa923316fc42449118176508a487c8530f7901fe38586b300fe1e92486c90d017202ec5b9490da5b62ab20c3c523030d17861bb85e08dbb))) (q (ReplayFast.packedGroup 6 0x10c9718211001f003c9b5493b8de62cda49cc7cd1afd22b63e888ac8a9b1534826862a845f14ac117491b999226d462c49178f9233644968d429207059c2cc84ee8da31f3c62645dd8bbe505c48194348b9717742e544a98a3e12a218ec3b30639093e0a6824e8b6b1b442da40dd8ad6037215ec19f057915563b0896a8907009465c41178612045a15cc0450906490c2aa8071057219ec9bf84349047067c41140ad8c3202b23acd41f0eb10b4e30c82d292232e143478c6a8e9324ec5718515190916262f185df16f501e62129345100604bc05880791c2219d42c440799c2201e429787488dfb518c4b784308a9349cc94a85492289089e306822686d7036c37191f085570b8c1b540df81be038c15540d39afe104c6b640a981a602a446a403b843a40ea005c03b03ce1bf4005490f813a26f247dd16127c123c628f8e248d7f4b9495584b7211505c60b886be91bb147c36a87008d7b0bc435e8dea914705ec0ca41f591ba07d240cc1391a11134e30f893909a62d1a405d0e51015162679c936283eb14b40fa88ea893b17e40cf861b02f214b42c4863b10321eb424e85808ac3053c2fe919d0ac21ceca36487f9e6200b243cc247035d210e6659317197d1fb65d5931717411fae20d87a68fb3231c401456f9f7a0792064c0c927f50e863f58ea286ff4fac58c424f878e093c00090c0849f0f1c17e9043049e41447298026806f1bcc30c824d0a46111401b944885830b8c7ce86f107420dec2038e97058109ee30193f90d8e09ea115c14d078e067417e83ed045615ba064c1df2885030e0a1814d078e0dfc30081bd01860324267809303291f5e63d859318f91e8e3eb87a30fb11ce639c879e87930f2460a45439396150c5eb47e38de6147c24d80db14c612e23cbc7690f2d1f6665187d78b26166c64e47d392224f1c5f3424f8346093a22ec45d0a95101e17184068e87253459f465992fa2c9a2c7c7d11085137628a809a894317742774463876e21e4a3044278936196220bc7d10941026e20b890681231f444a54087a8d6163c048809b010d108e23192ca81a33d9c068938484573c5411543af8fc61e92141c2830b11057634d870882b71f2460d4117804203740ad8025005a12e40ef94630246182c08b8ebd1066209c0ae88e90f9a3eac651415d96fe1a445e2411797d62dac1d7815d0f9a1ae42d38c4481bb056c211802d004a1f5c014811703be1f4c73284271dca037426e87c915d9137601485df0a260a5c3e48c9f0c320fec2cf80ad191903763eb811700521f4c2538ee51cca03541f0860d0336091c3488947017a224c1db8825262a072c0e480db02c203744a8888106720d141fd890f20a90cb64128893128d045e01487d7094e177c0ef874103e61f3426e9307065a32745758513052e045c2cf80811dea322a196c4a703e600a498383e10c1a066c2ef82470d22224c1db88251056209c440861910b2238c19687430e660fec0569419166a18aa26ec4dd157d1f5e2ef80290fae080c73281df084e3b9430587c916e22fc456c8c41112618641fd8827015a238c2e58c328faf00a42ef81df0e8207cc30587cd15ae2fbc5b78c3f059a057444986b9104e1864a4288f111c61ccc1fd85cb015a30c226ec6911705108e211860d02b60094016802909ba1f5c0ef94170f922d1c5e58ebd26de26523ebc0290c1a077c3a081f30f9a26644d98b4489bb00a40ef946309ba1f4e306894912b61fb4242474f8f9a1f246b147118f921f346e340778936147c30c887b00ee113414283508ddb103438046e7859a460a211c15b005a108c37381f313251b9e01481df09bb3b943108e650c32147c12686e707f64ffc747887b2782113414284dc88472634a31820282b7056c21187d11f562612211c7d11306056e0ad8025005a108c37681f30c9e00a40c5869112ed1bb63e881f31155122e2228523091606440ab44238846056c012803d0052257c348891488471f4401682758f9a309a0adc15b04ea1f440fd898484eb056c13a87d90fae05a46e6427582b636143e981691b0d056e13a80250fa2056c2118169110618844218169049a12842cf86330315056e21187d102b51ad6142870082b7056c0b4860d28860934421818b1d7a4c5447085cb094118ce28a8296884705a43a74275805a05a43274025805a00945f9860d04ea1f446578423196e2bbc31986ed1966177c289862b0b2632d498b86b48ddb00943e88caf28c61ad63e48cbc8c6700943e88caf15de108c65b802d17e623844719315104e37ac656877903be313c4748b86884709d401287d1195e00b45f9860d0f920f9465e931728c618b465a8ce719662e1c5778029121a313ca308825104e4c5447181c90396172c0b080db19620b66291815684eb00943e68cba804b09d40168423004a3ea43bc8f09005200841e880070f922ffc665947119e61d7416c4427877a109c18640258f9200922e5c59f0c6500962e586b51f56316c012800719e5009658085e32842209498a84cd01b61d1441388e30c1a14ec0128ced0a26241c2cf94711dca22ec732861907f602b2012c1610a3e1b9c67c8167199600943d3839f132d1b9e28f8e65123645da35ac1df1f562e522e5cfab17fd158e1ee816709dd1566580931715f1108e3e482751f56108a151c50f054510de3e88af28847) (q (ReplayFast.packedGroup 6 0xb9c41293150a9e056c16c8bf085cf50847208c9e80ef0ecc2f18f0d011e1f241f1807702b62fc4067c2f1137501de29685f90bc6023c2a78833104e4d14097931905ce1cb41fd8076815b518c05680cf02f71f245ca40cfa8c602b403c817b019e103c45e417b8bc6518c04783bf05d64da426086d9072622ec145815701621f62067c5e328c602b4462860900f2023c3e483e518b623a441293151bd60e8c66540ad80f2518c04780ad27f6033c4a68ea310664c54470815702f6130410bc7c9178105ee0cd94630f922e145e082cd139624b43d285270dc6252c1cf8700819f518c9fd833d0f92033c2078c40819f0e847518217193d02b68dd808f28c602b44a68ea3106e218441980e507c2066c03c85f90f922e141d882cd048e272c49692ed0dc6252c28f849b07ce0c947788381215e033c3b3817b1d1e3fc2056d463011e178c056833d877e0bac9b484c10db20e4c14580b110062094413931511c6153c46081578c1214542cc862a815b0ecca31808f0f920f8c0568bf11d4620e4499815713063dc435e875d051b0a744cd4157a8c6055c5f840ad8c120e8432486b9019e02b461941578bc601e430483a2815b166426e4079a8c6023c4a484f500f2076c10140798bc6153c4198827284239044ad87110042178c184854f1066209c03c80090b3218ca047c0ad03aa055c04780ad03b610dc30f899128264f9c0cc83b3051a02bc7208139104a20a441388bf11c61f443058b270566014c0108f0d12aa028c16cc247235d0ace2c9852b0a990a369f383b30332187c4c8806b07d6255405182470fa246bc412865882af023c30f827d28c63d6436a866b08564f9c4c88437074e431438f8955015e25ac123805302ae3c3405141579c8220940cc91ae815b023c30f80ad132225a421b8157056a3e24320864b12aa091c11380a3051a18b4029428d87620f9435e4227858e1e920f5c7d1164e0a8c5924157856602b60ef808f044e4c5c0f5860b0612055c5628aa9159e2b441f186f9126e20940568acc82af089c0f5860b011e1ebc0ab8af7155a15641f28e41126e209457a80ad92561e943d387530e3e1f144b586e3015a048a0abc19b03d6089c418808f262e0f0c30583e1051a048c0108f0d05b22adc55c8ab1155624b441988e30392072c0b080db02ae18ac2cf8ab50a460cf20abc50d0a1e055c55a42d987c2066c1d9842f09a6390449b882509b246bc12382d915c1136616c8b1689a72c6c57288f50e8510be1d987b9163220b459f428d87c2023c1139317085e134c55c828d1561134e98b83b3081e2c6c26989810dc62962269c3e115ca2c6c12386bc885f023c216c3c3003d103e2c984d8844f077c11342d98a46140a113d413011e07ac2168965044e00840cd82d90f9a2afc590880b15d60ecc40182472271089e0ef83c3081e089c3e68abf169a4d74590422787ce43341758226881f082c207442d8f9a2bfa207c3e105b21f345758b21048e0ec435e42d987ce089e0cd87cd168a25d455f80e715d507ae305808f0c3e09f4a3186d50cd626444b490c50e3e1cd439583e5015e4f9c4b58e4100a6209498a81cb01b60fec77d40af8fa22ca2051c7d11629023e4eb89d513a2259c1f0860b128e504c04780a30972008419693150392072c0b080db03d602bc11389d30b3e0b644044227890a2074786861903160c2431d87611e960fec1768043139d02be057862b085e274a0f5c50d02ae103a057c4851e1a18640c589d10a5a18ec42487611e960fec17690d88147062c24280a30b2616644e988090a463d2c8f483fb03d5028e4e8808f2826259c1f0818b014625440b384ef0a1a02bc20740a393a2023c0c584852826251c4b383e10c161de4051862b065a4c540e481610f4e089c38f896b13a5103e3e484d2844f12140c583e70dee3d2c1fd850d031607ae17687088147062c1f3894707660f840cd88e10f9207ac5a380e715d9023e28f894713a2259c1f0860b090a028c314842d0972186404789d31c82089c4128161262a072c06d840f0f4221142c585d301e1103e242818b081a103a047c147038a1eb420d808e885b028c3148485128e10b44e984d9a0ba0d82216c56b0316121428f9413128e27444b383e10c160e8c17687a523d2204a1d1c5f90936147c1f3832506a21364058842d1006209498a81c902c21bdc2024325873e1e92051c9d112ce0f84305848501460c9425c824d0c3220242cf89d30bf2051c1d187ab095201da192d413128e0c942cc89d3101202742fb40a38936147ca098947061218ac27788e111c6058498a882703964d14720880301b604bc4e980b10bf21ecc3128fa11f464a1c0ca86d91142241418a80a293af076c0c549d583be062a196c7c9168e0cb457649d38f922d3a4e8c7c91601273e176870285ff178c17f439b8bfa0e6a4e6c5930135272e2a780e507c226e22d9c3dd02ce16ca4ded30b100526ee123893e864b182419246bd83361af22d9c78d0b6613ba3eec7dd0a722dfa4dace41191d266e17883dd13751ad628f86b4845b0ea411649998f9a30624c2c7c917e1260e3e48c7492fb02c4151497b96ee31ec2e78c76905b0bc4123882d1c810bfe6c0946f05fd25be0b3899a92d7164c1b049618f9a3032146c1670eba0a324a6c7c916e1252e3e48baa86771f2460740438676) (ReplayFast.packedGroup 6 0x15206fc36d045901ee30489cc80ab003c06f82f500aa023c03d941f04fa23249fc82b519a2333c39a86c70a2617941138053197e164c3ae85b303aa2fd203dc08f001e037c2258b890c160bd402a8187199e144c04d807b19a224dc2c98ccd00a607e6291844511ad01ee28985e32842209c471882b116620944959315016e1ebc86285fb138204041f5884321c21ae436786c7071a014c25f8f711bd6055c24a86e317ea333430e852300f5061e047800f01be112c2f19421104e238c30582f500aa19aca3f871f19a225ac2e58053049a333206fc7d1001e061c4bb80df00aa507c15a808f03f217943eb41f984fa31e4289944d052e07545f141878fa2061a0f6c4470eb1061e04780df00aa003c0c3941f04fa23249fc82b50d721b1c0f681d50c16307c61080bb0546307429188d283db232439a819b0a9e1a44419892d044e34e20c3c0df001e023c3e481871af21a440e4418781be003c0c381c983aa193a0c3c0df0c020f8c123808f059a0ec402a800f0336153c07289cb106620dc3718857122e218428f82a504261c0435c839f04da3bc41b380b1070e4cba078c35d00a5037e30587d100aa003c047830901be25dc5bb85e301e231e4289868f104e238c3158187059205ec8638f0d0fad061e2f1860b0a261a3c412892b01720ecc0cc83e3036626f45f180db236631b48d7829f0f8a3dc43a9805321c2061c63d893718ed03c600787d101be2ddc4bb8055011e1b543dd866b28fe0e3463d8e41104a4c542a780ad17c5037e1f1860b0fa21f2402a800f011e0ec4166824701be024407880d5175e144c2ef80bb0d222d8c0f68bb103922e840fc91af0b7238c42918bad0826196c2e541f9901a238408c85cb0c56036c5d68593030e014a0e4cf0d2366014c06d81c883db0ec486283eb0fda1ae496740f1801e037c04887d10daa1eec335838d0dea02b45b140df848e023c16683b107c6182c3e88055001e187c2f19421016e192449f882510561ae40f682f105e64c5442e881110b2153c13381f703f203c416c90c503ca0b1469c8d3b0a2624dc4de80df02390b6632788fd058b0fbc0bb829b938e46ca078c05501e219ac36d872b0a3e1012078c00f01e2193a056c5ff015907262c9829a81e3178c007808f0a3e1c0437580f10a2a105c3d3809d09221e94015848e81e318744de811d01b602048d9943b0ea101560078497001e257c30f853f011e015413e803d0d221f343e881d5184d02b630e88f101e10156047800f12be013405b8247059a0ec42f19421104a4c542a7819900aa00f428989bd01b61f343e891af184e46cc6a04055809a06644af82470762187c29f87cd0fa246bc6138d4111e246ca026c7d10099003e00780ad00aa082c156827900421c7c0e482178f2209e20e4c5a512d61f34678405583be003c02a83c306120bb400f817b8f4e1e9481d8ec71d4e0d7c775819480ab02b42d280ad05da076c280860d001e0f0c1ff83d1011e0154059801f02f60ec44a2890d0a26106406a868f013620944159315102222cc0e581c901b6085c3e68cc912360bc467b893f04ae12f425f8411092a122c4758ce3126e33c210bd06120b604743cc8cc90a460cfc671905308ce214c82f417b8f9a3162056c00f00aa023c056820b055a09e436b871f02f63f143958889139d05ee0108609286a00a410b81db0a260b143478543052e1c52056c00f00aa023c0ef80d50786007c17681db07fe0f440569317123a05ec16c8513060e2d745be82970b26167c3ee8b790a4601fa183c513059a1a4405d8e1f20c22da45b0860b125a238c29185cb16c90b665bd8b6717460ec412387f882f70c240bd8307104a4c542a78be717d2144c30585cf05b22f92056c0d5067a164405682cd0d2202ec82d899906de2dba19ec5e3060e11043478825262a153c4b14307859a091c05b81af20b50b164128827262a238c2a78c3b0c55085e2c8896b0f9a36ba0bdc68f11d226d2056c7cd170501e603c80ad0bbe1642056c0790b22144c34882970b362e0a03cc3a103661102007c055011e02b427a830703b62314007802900424da43bc83d10436085c66d89031175003e05684f505da0c2403c8f0d00ee1e943d382c50eca003c81d4079811e02b402a82ed03be05ec18380792842209c47183090972055c45d82d98a46243a10bc7c9199502b60ef81db00aa505c04780ad00520efc010801f05b2086c10b894d0f9230cc61c868f05cf231c0ab42178042505c2a78833262a209c470815705ce0cf410b421b8f4a1e9c10d8908867b0bc41d989810eba0a3417042e792961a3c3e48d5685b3080c4a4874f0a9e05ac41988270d1e23ca056c05505da0fd404782d9015a0b6412383b1282e0b9c4a6815b033244e4a1040ada82e0cf43bb82cd01aa0cd478684b9015a25343e9942120b64194413837911c6441c0ab88f90d590cf6101894912ba153a173c19b0a9e1a4441987c9125a355a16cc9850612153c41988270f92244464b40ad87421a444c740798f92316a03bcec70f4901560ef81db00f2518c04780ad0972008403b88c502f618343e483e518b623a44128827262a24ac4718745099a058406d8efb00aa186437188bb0f8a172c3a9863b117901de786808f00ee25344a5819b0a9e20cc3e4892d170901de786808f0332178c1d980770f92))))) (q (q (q (ReplayFast.packedGroup 6 0x3054012854f262a238408b83f5000e03240ab80b526e21e9c39e87a5219a089c16481b302a2149c04641518a9e20cc41387c9132902363d6839f0e02137c0464009816a04cc007808f077a3054012854f262a238408b895b03be25242f181571666002205ac133001e023c1de8c15004a153c41b886101ca0f8408b82cd048e0e84152821303be252400382e70b2602d44a581672172427205ac3e7016a26dc3454133811e12140318117077a003c00389d30b260fd4064802d12ce00941f082ed003e25440b3909d09de1d4c286815d0f3d023e04781db001e0cea047c00f02de023c0c3813300521de401091f303be00940a8854f0bc64c544708157043605520c3c00f030e077c0a84187811e003c4748825262a153c01282e5028330541c580f18de647c406d84cc811f003c4a9408b8a9e4c54470860d052e241c2ee858880cf166c106820b18d101567a584ca801f0bcc02a800f00ce102404580f104fa23249fc871f0d72052c30587d10e92507c63c8c7b18ee25f404740f1801e0154033840905e6022c4aa86f311ba035407887d108121bcc46e858918f22ddc30585130d1e209c471862b218e31ec4bd87d70272148c448818d206d03c64aa87d101a74eb463c408b801e015403382f30116507c13e93f9056a075435c80f101a6052c31680530fa2513430587f10dca18ac4709315028207ac1518187183907ae60f8187930e13320a0c7f1289a30841f28d670dca055c27788e102ce0aac69d40d381e20ad4058818703fe0504069418791921c7c13e941f016202ec04787d11ae103c69fc86b911921c7c13e941f015e182c07880b103d6052e0f682b481e30ad40ff8141011e034e431814b0a1a10fa047c1ff025e18b4078408b801e0154033840905e60c1c06a818701a6023c3e886f317622ebc305808b0b3e164c5d680530a46111444881911de5022e05d85130de608840458bac844302ec4d582a2811f0c1c06981870fa223a441388e3286a003c179860b0442144c31588a500a6023c372422191d2209c4718d710b96023c6b24187860e0bcc007941327ce066406980af027239044128829104e22fc47187d10c162c9c49b82b3164a014c2918f290a0625a2069c055218e019e179805500ce257c014802104f21b5c13b871f27f217ec3e8818680cf0bcc48a8055001e0c241298307007a02ec171806727f2012435c822101a61bcc59b87d126ed034e179800f05c61bcc59b85df122a144c305862b11c622c425e87cd0fa2034a110d3f90d8e0f3c171839b08421bc4110823c80cf0bcc183800f0c3e227c48a803d0a26013417186f3166e1f44033432d8fa24db2026c915009a182c04d430780aa003c17ac2e322b10bce007820700a90b0e3e68b4484cf0b8c79e40558c3e099c29f8055001e0c2416182e3013a1e9c179803485870154133858f0316003c20b82f505861bcc0ea8f3d12f2193c14f86b90c1a0a8c2e580bb11c225dc98a802124060bfe6f5822c85eb062c28a80910b9e182430684b91e52193a179c67d0485099e007826700aa0c2401a87a70cea1bcc4bc42e78f922f4a162c6090ad60b1431542d98b6a00d2162c7c91b39099e02a8711090a003c17281df03b625241018e410c1a1bcc59b88270012238c2e5422d8fa223f202ac61f045a14fc02a85fd001e099c16f83cb0c4e0e6c060893b0ac214c410f884e84cf003c30f822d0a7e099c161861f045a14fc00783090ad6181a161c2e3001d0a7e3e888aa845b077c02ac7d100aa08b404888830316008400782df053e22ac347882711c6055c49d8416853f003c16f8780845b47cc007405580aa187c29f800f045a099e09484b8845b0154048818b12ee23a441388e31106003c0ab8417011f0b8c49d4055811e12e400780550252252202ac00f09720154a0b812903b6003c17283e9090a256c10194210de6209498a84cd01b6205a0e4c7a70f4a47a439d840d06f61c32047c00f05ca1f240479417039208b460a838b03b6253437991f101b6133498a88e102ae2cdc5e0422d8392023ca0b87c9001e0b941d98731104a209c98a88e302ae30541c581db0de647c406d84cd166e30ca0e4c08f001e0b941f48485065a305498a838b03b6259c26687451bd6036c0b0895105861bdc7a5837a82331434384408f801e01561728f3c801f003c02a8021011e125c17a8f8900d609e438f87d1171225ac668408f8fa2015401086090052003c047811904f21b5c13b842b0e3e4fe42ed85fb030e3f1439581c90b2614ac4b58baf0b76238c13f854b08260fec5048bac83932ec46b8868f104e238c0ab8d6707f628220c3c7cd26da2edc1b0893882330154014800f011e04643e48187288651bc63788ab0a260a5c0e441878796187c29f80210cf207541cd88ab274e193c058851301ca0a5c34086650b320b2404084171de6148c3d384470d66106a08cc61f001e14fc02a80210c12023c04888830dbe06640c388ab0a261a3c05c88251056209c98a881111c6153c0ab862b0c9e105c2c9858f0f92148c116811905921c2435986ef0fd508b649580db2366350c8d7829f1ee1061e00788830122187c29f805500421824014808f0f920f8c0c3858f05fe39044b58515104a1c7c20b892b1d263ffc3ce418780aa1b64010800f011e1fa421380b1082e0b9c40140558fa2) (ReplayFast.packedGroup 6 0x18c7d5803d00c6003c0108029001200944af402984f21b5c15e82df2095009603380290a26002401e80630e820084007804d1e520cb2010c7d10042002401e806302d21d040338275183e30847d48fbd03e6144c5f1802516c5003e3e88063022e1824007802d007a1d040b480670042002413a8c1f18423ea47de85130b262f8c04d8b6280c71f440078079005a00f400480b5081201fc0ea806300ce01d468485131e52431c029807b1a1501fe007887f00f30084004800f0fa23002033c03d0012187c4c88fab011d00f600780090042193c01688ad0c3e14fc0c5803d053e001c289858f03aa392c7948091004a25da01ec009001e008443f864e806f1ae41d582a6804b01ec0294021804214340128513005200dc7d580210a1a00942898037005214543148009082e0a7c12680070f4e1e94029858f23d21a6c3a986b50ece0b7411640378052002400788ad006e1f4468440378daa19ac36d872b080900a6004800f0c3e14fc05a81690079009601086290012187c0c58991011e3ea40fd89891f7a1d0405181f300a61ce43a98078804306fc004861f006e00842b78037004205a43a0807f0012003c01e85df00ce257c01482790dae40a41968733052e134401240678fa200dc03393f90d7200840b48741009e01fc13d8009007a02ec30689390546512c2918447091100863e8803700ce4fe435c800f001202d4045941f0042102403a807f0c1a342468580bb0546052c683408b806e0bd401040758012003c05740638012003c0314021801e002405a803700fe009403a808d04a63e2403580210116164c3e88d0a811b003c012807500fe1f4404640b58fa205d203ac0370012003c2158075015f1f4462e407580fe153c4198827006e09f4004800f11d2018e3e88b96806f0024007861f0a7e22b4003858f018601d425c802100c6167c20b8067078e053401b40638012003c456861f0a7e030c03f807509721e5c11683dd00c60a7c01089771cca177c306809b0c5613bc04888e102c20f1c0a69315032a072c06d82c080eb030c0048063053e177c00788ad0c3e14fc30680b5015e18ac4bb88e105be4c5403a82fe81870024031829f0bbe003c456807f004a045c05a829680c7002400788ad0c3e14fc03f8063018625dc0108fb1000e0b7c05a93fb00ea158c11640c380fe018c004800f115a187c29f80af09723994310858f1dca0dec061859f082e149c37687a48187002400788ad0c1a026c0618090815f002400788ad0c3e14fc03f860d016a026c057809107ae08ac003822d0b1e059c25040b58012003c456861f0a7e164c003858e815f01fc004800f115a187c29f860d013602441158007045a03242b140638012003c456861f0a7e183401281170a9e4c5447080af12ee3ec4003809100c6163a057c009001e22b408b8025074214e4758809080ff002430f818b1322023c7d481fb13123ef43a08955288e028c9f380af07ba07cc029859300fd023e004800f0fa22c12046c009001e34243488c5c80f30f74047406780121bd2031c593120d002600480791f560024a31806700f21d040078063005a077c08b860901ba259461d898d0a261c5404d808d12c501e603c8009042e019c00781db17c202d40ef8b5e816b01e400481db00ce003ca318c05016a0f0c60a8025059a182c2899317180e192403d809b28aa1ae4604859f01b650344948c02816b019c00781db158d01e6033800f03b62582033c00900ce3eac03c408f9bd6059c419909d104e1d0a03fc60d0c5613bc471816706fd01e6004946300ce1d0403181df001e009406e811700fe0234a1a8079059a11043d1898a80ff019c004807f011b0804353407f80ce002403181df28ba518c1618117129e224c41293151bd610b43e68b2080cf0024033821703be023400780090786019c60a80250a9e4c5447093170c1a518c48e808f18c22dd463185130366172c14b82c904be164c291807f18c9023e2a78833104e1a444748b9880cf02340049463001e023c12991f304ee008403380250bb60a5c28987cd1a45023e0ef808f011a00241e1800f064e23a441293150a9e3054012408f801e0df2046c009001e1f34588821703be003c00483c30f9a2c4460a802515ba091c1f294631612066c55780d5076e02f44498825262a22043a282ef02c202340918f0d0aaa207458182a9068a0ce4a06891920a90236007800928c62c245578893104e238c41488bf104a1f3458893171616177c306819b0b2614ac315905d0abd00261fa800f011e0ef4099800900c6045c01680250406001c064808d1e121de417583910726056c0ef894d016a046459988c08233182428a859902ae238447188e51256230c413827f102214f40d48c41025e3dc43ae852b065e17642ba871f08b902d605880b905161b644c9408d801e023c031802d0012077c4c28133001e023c031802d001225341fa80dd0406001c064811711d2209c4718157011a086c460408d811e0ef400f400983be02d4004808d0f922e12004c08f02660fd41de800f182a002400380c9004a153c98a88e1022e046459982c482330bac0048779011e003c1de8c1501ba04643d287a70e5e3f4a046c133001e023c1de8c15004a153c08b8009000e02d441a87f30f4a1d4c046898302ce18f49b9408d811e0024099800f077a)) (q (ReplayFast.packedGroup 6 0x246c48d0f0e4a35f2020c53f001200dc28588c927f219d4024912f02fe09f402781950082027441d80f4809f00249fc80490d8e00dc285912f02fe232433a83cf0c06067406140498092064c0ff804111924fe433a800f0c0600dc285819d04fa02a2024c04f01fa06349fc81ff2462012437f80c081fb4fe436388c90cea0f3c30180370a1606740ca80c3829e19340f8827111a9030606180c0809f4fe4363827d079e00dc28580490dfe096c2498421009d01260078049048503d63a685330e26201a06ec10921c5013602680c7801227d2061c94311524a4c23a9272818300246b5807f80121f3c6d2407390ca042c0898fec809b00245968ae905962bf2008c009161e2cb41b98b56801f077c01b850b009a0f2c0ce800f002201cc20582df0dd20a840da80c70182133c30c80fb0afa0c6a039c011001e00dc285807302e622bc07d4073806e142c039884500fd004601b850b009a00443b4800f095a06741e581d526920fcc2848158803700244e24011801e07549a480370a1601341e5819d113601cc055801102fe06341f981bd0b860e9438b87a0802318642c6881d0b1613f4276853310d1003e02683cb006e142c00887610816006c061824905be1ba400781b102e6503c1c881c7080d030e00d8011006e142c0268769222a1d843b28509002d006e10f8011009a06741e5801b006e142c3b481d507e605640498586802300dc28580c3079600440c6817302da06f42e088af0bc1004601b850b0186186400840c3806e142c0be844e816b00241ac40af8012028659687cb16b100462c58271108a14d4008407f81ea255c427404d83c2013203dc577189901367c4853e806f077c010c009006e07840028009004207840504021804200dc0f0809a804300dc7de8009004200dc0f0807b0135008601b8021049e002401b81e103aa022c184804d00fd01d617187a7207647a41d7403783c20024010803700ea077c68787cb1a663e2405a4075801200dc69887cf00e900de0ef80af0f9600da057c009015e008401b80c301ba099c6ba40dda0ba00242f58d3f05c607543798c2507ca1d7406e40af815e008207bc0090a3e35f4342876c81bb059c17887030d724b9c48f931510e238a415783528193480c10e850906f5030e01b80918f5e14fa01bc0090042024401b80af1ac216ac7c240af85c6410c10e835b098d00de01b8021015e02d602480fd056902460ea80091b16008461280911a7e02d4024875d1336084c171823a816b00246c580af806e102401040918012362c01b88c927f21cd43638226806f07540048067012244bc01b87cf18920d346af40919f12012401082e32086087411c8041098d019e0048e9a806f002469f8d8902d63092010c1e10012008404881df03aa002401b8067004202d40578fbd013502d60048b0f1a0a302c68783db02ce184407281cd10721f2c0048b0f01ca066c69982d51f12319a01bc1df03aa00240338021006e05340e0809b015f0014051c00901431f2c596409b8012138a01bc0091a1e1f2c0048c0b161e343c751883310ae0b3c699827d1f124fe4690803718cd0246241800515f9019e01081df00ce0234047c08b13210236004838281170024002407f8e822d2a03dc4f100f30024272407583be343a033c009165a0014687404d809a018e004800515aa2d5c2b88b1e809b00246988d050ae2302a010c1d50041008e1028034804300843e58022804307840ef80208053002412540218012008c61280290012335459680e5004231fc166804d1a7e091c1f0819b076a3a8c4d28833106e35d449088610a3e18048c186e300c60d4435c839f0eda3bc46be83870735018e42b8247059a0ed4058868504d900f6049803c809b0f840cd83b502ce0bc43ae8e29262620cc41b88350fce218443a829d01ed00f61118240804300241e58cd507c203941da8ea3106e204401e8d7d0cf20e6c02680211a7e1af4149898080430f2c1cd814f02e200840b6404d801202c46ba8657022a143428880811ad63bcc2498449088e10a40b680170e5a052201ec00919aa3a8c419892104fe0394308819b0f5e0c2429587270bce1db42b686b9092a00f46ba8601019a175c270812f0acd00f629d84af0956195c33282c9010215cc01a402980123d8c01140258012077c596402383c200240148023004a2fec67e87cf19f623249fc8f890cea1b1c62b86c3044e331a014c0090046078457e402383c2002401283d5075200a45ac8c4b059e066c30880e51d4602844198837262a358442b886111160fe41b98dcf007a32a412392ed0dce00b418586e3017609a40118dba807b00f436586d3044d00f600482e901ca225c38191d70a1a148c27590ed0236369c23490e68053002401280290f9e00f4624827d283e4fe47c48c35187a1ae45f680bb282a052c42d87ef185d00f600482cf079e180c75180a110663d6446493f904ee215c35c86750d8e00f41138d530d1a31c201ec0091b721a3465340298012009456a819b0f9e2d5c46493f91f121cd43638ae9044e2c7c0b3875d06da0a62012c1df00520092016c85712fd00a600481e104fa362a012c00903c230946c58d75165a335471686031066215c9fc82770d7231fc1d887368023213c00885e08043024c451400f879605b499a4009801207540104009807a) (q (ReplayFast.packedGroup 6 0x19ec44e884928ee13f406c83d10036045c0d8824f04060b9415e82f107da142410f401b80360b5c938927308ee49d216bc2d7250e11b494942d788e211ac94442a9849a07cc0ea81dd02f2207479481db23d21e9c16b82a90e6a07bc1fd8e5d0e020e4c1c5904f26ae13b433742d78f4e1c7c3d2808b006a0b5c33e82c91d8d0b5e1d083fd01160b5c202c24f0f9608f21fec2bd0f960aba16bce41027220ac4148827116622fc446820d01be1f2c165420d84ea083413d41f39e1a07ca126c4450a46093446b41f383ba076c197835b03e60b1408083f683e73ca40ee81d5039a06641ac81db065e0ff40f9825d09b6107416b823887fb07740ed80ae87ef1f2c0e043ed8766066412380b7110220948b341898f960d32063c32f0116093c0c486af033e032c355827b057a1a3c09c8829117e031c13880490aa609d436e852087d70914123887703610f3e36b8fc504f21cac1fd8702879726c44d743af833e126c2ff858110010eae1bd846120410dee152831d08ee117c80c431d88f611e421142a593464fa423e846725890a3693b928b096641d212cd3bf0866490c387424986da0bc418e85e90d62096406f420d8bd2144420980b9097615420dcc1b9170a18e410641b983721f2c5bb41b983c608320a8c90d016e2e2a061c3e101ca26e4751407b818601ea064c5290e1500863bc83eb04fa05c419781b9054a0084064815107de05dc0d7c8af07ed054610183bb051a13344198827069e14f46f0827a8193036c8d9828d01ca06c412483ed05be3c62063c3cd0dae3f143db872b002e192c11340ad81921d8c1fe407980820792008c01106f601e404581c680f301e4008837b06e2022c1ad401180f2023c02081e51cf202b40a88010815b06a41b98482802301e41ec808f002201040f28e79018e13fc0d787cf0a7e092c10b824713420cb4056866a835f07c41b981ea80f30cbc03c808b06f501e60d78e7900f207920d7c32f00f2022c1278271035e0eac0a8c2e902a10eae0d8820307660cbc1468e2d1066209c1a787c704f610ac13e41af83620f8c1018199065e087c06380b7048e00b40d788330bde17b413e827b11e246cc716828c80f301e405043a58cee1c2a1d1c52d0c090e56205881b07290c061808eee87430cec3e58202873705fc447856886cf1e6c1b340398a8e00e21c6c0e507c2508473d86e6801300244e143838012110a1bfc009254d0df6004933086f700248974379801238f21b3c00911950d7e0048a9c86bb00244b6435b80122c7a1acc00915f90d4e0048c5686a300245fd434d801233f21a2c0091b9d0cf60048dba867700245ee432f80122cb2196c0091b710c9e0048b42863700242d4430b801216b2183c0090fb50c0e00485ae85ff002466342f580122ea2179c0091a090bbe0048d5285cf00246a442e5801234fa16ec0091abd0b2e0048d60858b00245a542c3801236b2160c00918790afe0048d58857b00246be42b5801233ba159c0091b850abe0048dc4854f00245ea42a58012360a151c0091b950a860048c2e853f00245b6429d801230d214cc009182d0a5e0048c0a851b002461242838012312213fc00915a909f60048d8a84f700246ba4275801235aa138c0091b1109b60048a2484d30024633425f8012348212ec009161d096e0048d26849f0024687424b801234c211ec0091a6508e60048ae8845b0024638422b801232a2111c00917d908860048c92843f002463f421b8012326a10bc009194d08360048b80840700245da41ff80122efa0fcc009178d07c60048b9a83db00245e741eb80122f6a0e6c0091579072e0048516838f00245ab41c180122d620dec00919d106ce0048b908363002466a41a9801233ea0cec0091895062e0048da6830f00246c9417d801236920bac009167105ce0048d1682df0024670416d801232220b4c3b70ccd058614186ef0b8905763a5871c82b71f1c6b641598da649b20abc0a522e105569a987e482a346cc0ea91a702a2442c36c91d682a346cc07c80f3234e009c18185cd07de272434f817702a208cc0c9828922560e520a8c3ef033e090c04c91d6829f08cc15f414b870e39f20a4c07108a50016004800f03c20012099c82101ae4c9a08dc75d07c21af4146898081fb0024638875d194103de393859506c1028600481e101fa028408d860101ea00dc285819d026600240ea81e10292309407e8d0f001e31fc08d80f5006e142c0048d8b077203dc66a8f0d048e1fe469f40f78de6097407b80db0b6d052600480fd03aa078490281e107b203f408d80370a1603d400781190292201478681168293078444593150f96002471684cd0d2a33f208dc0f5006e142c0ce811b0bfa04ce76588d112e1046e0f080fd015e002408d80fd03c2003c0998c7f1a1e35f46b58d8b1aea1c9c05d86c111b242547a041338012046c07e81d503c200dc28580f5001e46641ec813302320b44786811707f2222c446931511621f2c7168dc51b7633f46d380bb0de626ac7a041338012481208dc0f5006e07e42854119801227e208bc7cb016903f601b850b0c5a03d2061c0c3180e1c8460740c38e4623b2060c0c1018503d60f080408187236c3bd92990f164c02060c71f0efa1dec97b8793253502a60048d89137e35f2027c9431152013c4ce846f2565013e23d94568093) (ReplayFast.packedGroup 6 0x19c0ed801b00a600dc0458183005e07e417a81f106da1f3c0f58867013603540dc80d9111a0b44711892d025100be04581db003603f40c085e902322094438804910ce00bc17780df04bd01260458011005201244b98378805f02e4413888d105621644088825118624ac3fb80530a5617a41d6819907b2022c433820d06f609a413682f307f2183c3ae8f71110a1b8c24c80c705c6120c123941505aa114444084ab01c60bdc19c811d1dc200ba063c0c70e061ae4231420d87b2037c116833313420914123909105fd0606045825b05860afc7aa87cf01be219c15940fd83b60f6404585fb04ee431c07e837b04d20044158837e81fb17ec0ed801b04ee431c1bf83791eaa037e1b683d9104a209c438888d01be2014164804d01fa06020c1c06b0116019c0ed801b00a600dc172827b049e080c178819907660aa41ef88251102060c15e85fb04ee087c1f5824705c606c20c1c1db00d6022c127827b0036014c01b8203055220a445f882b116614ec09c852b0306417413d85ed041a15440b5c523013a10442494129a0b60b8c0d9409b86da0f4c06f8805059e06e420481b280cf01ac04d812900cd026e0358129068a0b2c17681db033a066c1ee81df01360cec11e83b308060bc41b7816b055e0a8c296824923e608ac05b87570c260ab44138255069e069c924833d025e237c47d42ad925e21cc1a54255813608f41d9882710da1f9c12a834f063e04bc200833c8493026c11e836f05e206741a683dd0eae184c71682e1106a20e443a893323c504a609481db016b04a404d823d059609f405080b507520cec0cc8249069a0b3c06f888b111a24ac43888271eaa390419e82af093a0a8c8d7875d0d463dc2124c09b04fa028419d80b505960f4c094823d1c9608ac16882b104920cf4157849d00e904a604d819d054a026c1768129055a01dc3d291e902f608161028898855b04a404d823d05da077c19d83b305960a8c6f58833104e0d3c3d291e902f60cf47e98fb882530b2c1ee809b23e601d404d861323e608ac0ef833b0f4e1e948f4875302520abc82c87fd01d3273c41286e312561f12035c1c100c70d6c03580e9055a0bac10581cd058a018c12e8403079e071a031c20b058a09e436b820905d60ab40ed946307863ea4814873300c60ffc0918393002e0fec742844d1ee903a6a31832706b608e41cb83090792077c1ac81cd01aa06140ed83db048e06641db827f05da184c4498825262a24ac4408deb099a1d1417c80e905f60d1c4d4905a872f08e41ad825d03be07340cc83b128c60c9c1e18c1506b2091c89c889280d726441ad832f072e01ac0e643979f7a0282035cfab04ba0e5c13c806b0e3e1074162439784720f4c12490c70589075e30781d686f7093c168826886f31f3c16e433385ca0b44116432181b2061411041d78036048a05dc1850176075c14e408d811a093a18ec08b05490b5e0cc83a9016e0cca169c7c7042d0aa6045868f049d060e0458182854b02840f24259854a0dec18e83ab202d0216322808483eb1f1c0f541f3847a1f1c12541d18036014a0d5c3c1182906160c28327017a07320c2c0bb016e07e20bcc7c71af1034e06c80d3016e2eba0adc17902b635ba0bcc7cb0f9e36a208bc3d907c606c2080c483059e093a079c27b059e06f206cc0b9017606e2063c245048e21dc24140a982da0b340b7408f890606cc72082b480930f643e781a90356092a00dc1dd00350106691836d1aa9006e06c80490326076c00d80c7011e0104101824f01b201240798011022e05e430d81d103060af40c28139002a02a48a240c7818e03660ed801b011e010400481f3011e006c04681f301b20f448d9801b1e52076c08081ab03520bfc20182b483570eb400889910f9e06aa080c1db003605e430d819f020107ce8d981db0036023c02081790c36067c0c18101a60a1134080404982f201240ca40c78092006c79480c703e61f3c0d441f3875a023c0ed801b0022045c0bc861b07aa264416781d107f222343e788270496390415941d18c764c14092856522c213b427e90d281f304642f482c2818f076c00d808f00820022024c1d101f203cc0ed801b011e01040a98049030607cc004404983b6006c047801101e603e40a9853f01b60104794817903ea06c4127820300920af41908e41018e2094026885d070107d60ed801b011e01040f987cf03d507ce0ed801b011e03cc07c81531322004479483ad07b21f3c0d4824b03571754159408f8036076c0474101820214fa0c1c24f04060b9415e840304e104661d68f550356097c09c82c2822f006c0bc8285022e1114290858d0b7e1744299882323664ce43de411783b6006c0ee8179050a186c08b91b301b20e1c1cb81190c76051c46f84348233096429f411783b6006c0ee8179050a186c07983f10a6a060c2bf947709fa045c1d1824d0a7e1ea41d7411782f20a141f8853528ee11340c1801b0326107c895876e820314b40fa401b9e1a07740f9808b03aa05e440e8f2903b6186c0cf801b0202127431d87611e96015400b88d1009a22dc2ed83a1022e046410f411781165084415882710b2223408b81b104f61a9413e411786f2045c1fc4285808a4b1a126c583086601140ca401b849a07740f9808b03aa05e440e8f2903b60aa4169851f0f4e47a435a8035050a)))) (q (q (ReplayFast.packedGroup 6 0x37c23f935681eb1cac26185bf0f6903a606f870281c7045c0b9827502da061c05789a702dd037e3d391e90e6a0fea063c1e1015d02ce0be83f50c72056a057c1ff015e18e45e040af83fe1f2c0f18bac815302a469b81e305cd02a6054863905cd02a63e58d4c814710d4a418432813707f4132884111fe1b12035d2331ded01863bb8060801f077c003806b0136003c1df82eb219a00bc0ed8055015230549b4835107a2184c3d287530146052c05880e90a79028e3d786d9081606f40aa84b881370efc17590cd182a0bfa035c00f077e0bac866802f03b601ac14c8e2d0fbe4da441982ef104e1b6429e80b1029501ae0ed83bf05d6433402a800f005e01ac1418e2d0fbe4da441980a3065901ae045800f077e0bac866802f03b64da403582971c5a026c41980a38d0e146a035c3bf05d64334017800f07761ebc0ed80a30f4a47a47a588990972046c035400f801e008e0ef8006801f0efc17590cd005e076c045800f00aa0a7c17a81f103d60ed460a81b31c5a046c41982a71242008c0f680b30f49008e0f887af05d614ec3b686b9004640c2051c3bf05d6433401781db034a001c04580c7015e0a5c60a93690146120a063c1a503b60efc17590cd000e00bc1608c1526d20ad4051c39301461dfa057c3bf05d6433401783bb03b6390403781390e4e209441486b9262a21bc60a903103ee0c8c17882991c5a0bfa054d1f30351028e0d283bf05d6433401781db0d721b64003808b013601bc16087df0585026e14b87df04bd01ae175802f0f4e47a438f8fd3139e3ee435c8ba7053901563e3802e802f14b40a3813f27c1001e00b8007038e01543e3842d038101563e3806a802f005c0f2400d826a04c40064017800e076c4c84007800e076c02a800702ee026c00b83cd07de1b5c9ab85bd024e074a04dc0af0ef2005e00380171cf2001c0ed8055865e1f2c0354017800e005c19381db06b208e4197804d00aa01de3e5802e80ab01541c48f5907ed01560bb83ef048e075c2e6836504261d4c1cf80550dc6388202ac3e312621f1200bc007039a129c1ac83e303b6026a003c055064e09fc0e681e50146001c00b82390ef201aa00bc1c103320d7403583e71312039c12e4007814607940e68055064e17b400382c905d608e405e82470d82118a003c1cd00aa0c9c13f83e503ca028c05483bb07fe0e4403b8007058a005c11c80bd1126091c360826e802f09fc1f28613015243341ad80c7041e1e943a98016818f39941808123025e26b200bc3cb002e148c3b2817512de048a03bc1e5039a09fc0518055064e0f9405490cd06b60eec148819904ba250408d823900ee048a059c1c50ec23d2c00b4077a3d21e941028076815306641df83bd0472250412e40a383ca015419381cd06b20bb41f4839d038247cc11c80bd0d82417427d409b85220cbc1938239009a007412380a30d7226840e085a704b901be720933b0ed901560f2809b00de09fc0e6851f0166015411c86d90e150156a3181c10bde09741d9835907ca066412380c700aa20cc41389210fce02a47f5831304c5031e0e0825d07660d640cc82c505b239040ba882501ee46bc25c8f0d06b5015626680db0a3e0154091811b06b60c9438540558a3e213477d86eb00a902ce17681e4815317bc0cc8827062214f472086b901621fa4162409b83ca0ef400f81e506b60bb40f281cd04fe07ec0e083bd06520e4418682c50152026c25c40a9877617bc30983e51bd626043ae81670a5620cc371878d2902147c49087070a8e3b7a04dce651dca01e628f89ae80df07941f482ed0652079403782ed064a3db2037c1e504fe07341ad946300de4c542668deb0fc501be60a83bf04ba209472082c5039201d2033c06700de0e0c03c872701ea2f7c7208825262a026c7168cfe813714947208825262a1bcc26680db00d901e603388470f96371a037cd3500ce1f2c423406783c60e0a030c7c70351012e0bf876b060a18ec0ae40498092093c1d681f080930ea41d982028073077c050402f80ce00bc025806b00ce00bca31831c805f00bc033806b00920bb4103808b0072219c0bd405f84460b341a8403980d6019c017804901160f0c17683ff07a2081c0ef805f01aa0c8401c905b00c219740f5832d0496085c2f688788073012417681df00de237c3b8832101aa022c0598207013602a40c88193012e0274839903d206a084421a8121208a049401c90ad20ed01be19080d5011602cc1038079013641e401480a9032201bc839903d20aa1e0c1a482dc8153081c7f28113020e41c4815852309ce13b405488eb0dfa063a04dc061059a08b4134836f042d01e619080d520b641ac03087850f7e0a0c0f5832d042e17b41c6405f80d6019c017804901160f0c17683ff0726081c0ef87a904a6082c10486d70d4e09e414585bf0b7a170447790ad0032449c00981bb26d6017c03c92490052070c12040798116018403c80e505320a5c1b7828280f3433c04d90f080bf4dac484938d05da0fd403c805f0481026e1a0878505b9018617f81a906de120a02fc191038600a4229809b00be440c88f90a306ce448202fc06100be48ac90f923f0eb6256204dd191235646b41b3912880f315e40e18029228e49ec90a929725361a248bd40498092026c0458078813718b40f2404980a600dc0f2402f80d6) (q (ReplayFast.packedGroup 6 0x472c038818108a618642b5810f010613ac8e791c90d7605148e18c11057247348e8878f0a3e08a429d831b26f21a0a0c0c10f0106472434e86a12396474c8d8814503221e1c8e1916b18224734330806b2381043e8e480fd2395042608781091226069a018c0f7006105f611087d5192e17d431b822080db4ffc036417583c6001a0b9c80110f614147478f1c82df039408a84f3101a16c4147416d968a2bac3608b5a82cf1e9c3d281590e110576160815d03c630820aec15d1882037c3e78c3e82bb1ebc3e58c4082b70eec1dc81b882b31c4c34b4155a57a022497a4151a4a2495c0899266829b493c094924a828f04e409f824a80ff11cc03f414588e201fa0a0c51100fd04fe2d1807e826b11bc03f413388da01fa098c41500fd04be23c807e825b167403f412b8b2a01fa094c46500fd049e230807e824b117c03f412388b601fa089c45900fd043622b807e820f11f403f40fd88ee01fa035c68900d503ee7aa82a881870b3406140e785d2056206ec19901cd034630982aa819b1f3c3e58dbc814b1f3c3e58cfe811311ac03f407d8bce17bc0f64065a64e019202bc761103501460a880d918a5000602b80070c2e19fc028910d0002233409984810c61015e0008051119a04cc240867f0d4209cc1188057021a022421c80a5000a01f406693df24c501f6052807d00a2022433f8439000223343508273026612041188057021a0014068885302e20ddc297855703de13f40ca8e5d05020d52068c8cd057618fc0668195028a03ea066c1cf24c617c400781e4814b19fc0288001119a04cc24080a48113000402888cd0266120433f8089014b2284045910d27a102260008051119a04cc33f823100ae233435082730902043427e8e8880af014446686a100fa19fc0008057014a009c03984d50112390c931853709fa1b22044c05100ae01cc26284d509ae01f4052802700022334350867f019a242c45084e90246022c09681d909fa14dc15b883e80e74464002910a80af000433f8051119a1a84139813300ae01cc11884810e1501ce0cb94371c2d015e02888cd0462000433f86a104e604cc240807301a2115402b8089020e044c889879b031a428407e853b0a8e4e3470b911709aa131435688f922760c2c2b580dc81fb0494889408980ae01444668231000219fc35082730266120403980d108aa022414a879b031a03f4093848108aa109426b84d5098a1ab447c913b06060c2c2a3856b203e03761ab84f90e09022602888cd0462000433f86a104e604cc240807301a211540858ff30f361ab447b88f9117244ec181853b271a129c0e5405780a2233411880010cfe1a841398133090201cc068845500ae401406e900880af01444668231000219fc35082730266120403980d108aa04a414a90e90f36015c0c68089227d04a602888cd0462000433f86a104e604cc240807301a2115408490ed01bb1e6c06e8127887214ec092c303119e4d0a06ec4a70d5a23dc45c81ca80e701cc43280dd2001048e0959262823706d406a4119992a0b446bb40fd9fea3fdc0858fe8809f013c249807e819312d479040c78bea018a030c061069903160628b5b0f9e2cc2062c7c70f962cba048c091005d02ce248825900fd02be1d293c0812b0a3483684b120e10196246806500fd021e043807e80c7022c0034025882601fa003c00700462642003c095004a001c1e380af029a0e6c860402580c6070400387cb004902be0038037024502a60ef81b8812b00e4003407f80fe031413a8655018a01fc13a809503ba307204ac0c5012a056c03f80c50c7209d204ac0c500fe02546b480a901be35ba054c0a900fe031431b82748153031c057807f018a09d459285c10be618bc6b287df0fca33344129315099a036c3798a62812b031403f8b25012a20cc71684cd199a036c03f80c50ebe09d204ac0c500fe359c04a80a9018e02bc59285e904ea209ca108c770232031c03f80c5104e21f41e28b2504ea02bc9f28d6f1fd614f409784c921824c9c36c8529251d02562958613018e02bc062807f164a06fc13a935d0eba37ac0b389810ae2341c41a86e301661fcc9f2857b1ade10ec04a80fc818b078c0ba80c7015e031405b83b7019220cc413853d069e062ca3181868193078c17681db054205d4716814102dd031e0ef807f03c209d2062c00f02d901fe3e581251066209c08d80c5191a01fc30b80c9018d049608d812518662cf403f8e2d0ffe3392092c1dd00fd032603f8893090e365a062c07f02361f2ca46807f02361f2c30980c519ca0b7c0648dfb01b61d7a064c11b0f96049403f81e1015e20cc4138f551b2e1b6406440c582361f2c092807f03c202bc7168833104e3d546cb85290189049608d87cb1679046e06f87cf016501fe3e5818b01be01fa08cc0b30f9e056c9dc8c76816704640598d6c8233078c0be40fd9aca055460e40f78b7e171a07ac6150cd903a63e98635159d037e3d780df0c7200ba071c0d9178602dc64740df81be1b1c367822681bf037c0718fc504ee17046f7822681c703d406f80e30db63d641c483870716479c07481ee81c7038c3d38735044d03a6163822506c5038e06f870101ee17d407e90c50c8610c42e086b704a20e649fc80e90592262408c80e303ca46cc2e684ed046a021a08cc2ed01d103f606f8a0881ef) (ReplayFast.packedGroup 6 0x19c03d40d180ee0bb403193210e95032e06581750f9e2c9a065cb450196037c5a340cb82ea1f2c593408f8d66059a016c525005a00e4004402d8a4a147c065808f01a21ebc003800f011600140cd850d034a0eec19080d50cd214f401680db01ca20940f980610de647c412280dd07ca015444082f105b903768f8838b21990346003800f011600bc99083e703be08f419e835f0456002434780dd104a03441a6408f8a4a023a065c52505da023e0df80ec811b0234044814524bd023692680fd24a100460ed80cb0a7e001c04785fb04ee1d04046801101e609c410b800503aa39e41ec80090352040c40240f3819614fc04785fb04ee1d0404687cf1cf2045c0d8821f048e001c0ea8009016e06641d8800501e6217c413885725da0c3c0b440f3843e001c0ea8009000a05dc1f791b301b623c41c0827b0bda26ea065c1db0196023c0bb817107de06ba065c08f00c6221c01b80490012001c00280df1cf2045c0798321019608f4115827d069a269c19e40f3811e067c30e851f09520c9438040cb822e00140bb83ef0bde14f4412885d0f9606c410f829b1375023e0ed807780c603b40508009011e00bc0658077057a04ac0e840cb825e00ba03bc077011f018c05080ed021e023404780f303a1023e0768063000e001405080490216043c0468011022e00241fc888d104e3d5407c808f1c820b5c1fe80cb0435043e03180df07fa043c202412f8f96093a087c06301420024786805320ba14ac7208829117e04e42f4810f06c104ae2958e41105222fc09c85e90e4e08bc087c55102d604aa085ce7901db018c15240c9800a022c1c18622807307840318038818f12dc04ac265012a31e2061c53d28a617a4679409582fa325203fc28d01920252039c1410189008e03185f102fe18bc2f9824d0046013a014c07f249e497409a90068047018c31780c70be205fc2df85bd0b161da42f982fd03263a0c1c383c5288a08cc198925b046a1c2a004c0230012037c1d040098012008e011800f00e600a40dc8005020e099c06181db053d030e03982f50366022c0f882f1005e0ed400781b9048e0b82039c42d067607d41f382ed0ef20ca486681b90712001c0ed800501f603b41be829f020e0a9c1f2807303663a8c07280c280e7076c03940c38a3e0a9c00380df0676056c0dc81b3048e030c77886e3073e522c0b94107800e0bb40c280d50059040e16b888c820326cca1040ad82a20534091814524a900b670f905b005a0fd43bb905b015a00bc18383350aba24d2016c06303b6077c007829f037207c41f28101036638b4016883282031bcc60a87090716143408080db0cad02b603181db0a7a209498a80ad052e133471680db020e120a056c53d105621642f781df001e056c82d81db0206088c35480ad0de60d441f189ba815b419c3e087c30159040e29e8825262a003c0818e2d099a0d4c06d8107982a0e2c08041038a7a2094495905b07ca184c85f80ad8a7a20ac42c9067139e1efc35c80ad062e09aa080c6f323e103ee06f852301f61e9c3d287090d6616d40ac40fb8a461e9c38586b302ce3d2c32940b5800a001a054c615262a1fec266407da1123f9c083908a80f3420c094908a80eb042c081803ba0fa422c0a29088800b013401d807d005e1ebc007800500df01d410b4005809a00ec03e81df000a00a602a81ea800b013401d807900fa00bc3d7806107d20b241ff838b03be02a46ec8825262a209c026800f000a0b241f2806f025e1d143a98f99005101f601d8079009a0b249908061043a19c203ac7c7045500ee03c8063059201d401d80a9009a184c00280df001e02d40ef835303661e941f2875320ba03ea03ac04d00c6003c164817b00f202a40268c1507160fa400782c903be00bc0ad819b00c61e9c3d2807507ca1c7c3a98101037207c417a82f10c26043c097892111b21ec40fc81c900f904be309892f10661f141b584cc821f1ae412b89cf0fce1b8c49787c482030f9401780630c2603ec0568103064213340e488330436209c7208268815b02b429e40fb816e3764056c4fb104a1ae44958fd5139d02a6031804d001e0014164822306a20a5c10381df033a0a7c2f780b70f8e0a0c3d3803b0e3e0a6427d82f107be04ba03cc04d001e0014148805f059a38b441980a9059a0134007806304d20ecc16488271c820d3c10d822128c608ac16991e91e9601e201dc0ad00761e9a079c20304e21c6415e40b584560b341a6820710d60672039c86b053d01be03e806300aa07ac10b82b304960a0c16e806f07ca0bc40974037806e142a032c2410486229c032404d800a0c72010c6170042482c53040218c2e1d4449190b6800b07740ed80b5009a06048dd80b5009a001416782030332043c0458101009203cc07d88251256006c029802105ca46bc1498f708043022c45780df004246cc03980e70069060605a810f01be06240d8410f816a076c08781a90f9e06c2087c0b503b6018c08081d5009a0b3c101801b04e2014c38c82bd0f1214fa030c061035102d60ee81db016a39e404840b5821e037c0ed8e790f9602d203ac0750fc24602087c1db00c600e41648f31021d04be12b893c821f018c1278e7905ca0bc41ef82030332012413d9027069d01fe03f812f0112400a03fd00500fe4932038d1c900e2471409491ca80e3))) (q (ReplayFast.packedGroup 6 0xdb40ba8b28802b4a240a292868027029c0018287077e0f3459487cb169d003604e8141094e08a40018039002a007400680130066051487d805700ea08d40464013813a005425382290282003400d8039000600740118013009a015e04e81410ad648643449271032606448a591a52315004e25380d504a645c404f8013013a050404b8131004a05140ae911101c20394026922d03d21a2410c884b271206dc07780830402057c8ae8121017d01363798e60801b00e4001809d094e08a40a08015003a025c96e86bf016a4aac889801322e203540988025013e006c0ae800d245e08d4119808d016e020c034815f03ce20f48af819100ba4682006c0e501c24b7404e92ab02264b141298023007215ac0f4800d010603bc41e931d0f2a085410c81630d2646842c292ea801b07a4955809704024a240af915f032246847fe833f001a2e9200ec4a709fa055c00486be802b02742538229000600e40248015003900c608992c4803b02740a08093094e000c01c9171006600ec35f814501b2006c00e90fb00ea023411b8fc8803b129c8b880ff01560b6c7e4814b029d00560a084a70946141c0ab803b01b23f2411b8704801301b409481452541000e02186b90072012404880bb0322000c00f805f011600c42ed869d00120e543d3871f002a032c00e815b0f62249c3fb87cb0cb100765608b3115da00741718b00802b02ec0c98003046e00243d3804d013202440c8804900ae416402d81430cea1c7c00f805f011600c434e83950236176c37d82c9007a010c35c8039015e031c06c8015101a203c413813b01522dc2063cbcb187226540548824815f056c3d889251022005405784fb0f96034a057c7cb175d005604080d9023a04540a080db094a0052004c049000602ec0c8808b00be08dc0c9804d0132024401e80430d7200e405783310192023c00480671a4634d45d38b9c801344dc0638d2500120502063c7d5018d03260488043018a024405d8193000608dc02680990322022c05783310092017c01e800900c6019c39291370e4605046d840c79a12211c5d38b96811f2c4458987d51609000e026808f0012000a057c67526b1023e3d38675011d026629680ae8007008c06386b9000602ec0c88091007a010c024805f01161acc38486f307e6237c3b786e10e36026476340c781760644063932a80c7018c0aa80fd02664ae2063c04d0b92008c05d819100921d9434e8160809b02ec02480450cee013400f40bb809e4774038804900be4f8a000c2410002090a05bc0d5014e4c4205ad2f125760224972406d80da4aa49518127256501b603692c302464b72036c10d02664b2a002c06d000900c60188004815f3ba4002402180420012054c0a9000902b628c80048147198c00240a181460012048c1110009022e07a8004810f1ca4002407ba04a001203bc655000901c6075800480df1b3400240658c6e0012030c7730009017e243800480b3239c002405589ee0012026d10d0009012630a8004808f185c002404383c6001201ec1dd000900be2928004805b1474002401f8c62001200bc5f3000900466bb813f1ae1003e3e38c28801300142228058800f4dd4002c007001e022c00882ed000a002401680b50d661c2478680fb007a1bbc22987eb00ca025c05780ac8013002401788b5002d0026021802f00920044007808b05da12e4309806f087a007c05a8009074e0e2c05b804700c20f8475180e50ce6091c0b7883306ea08f41708857061e0422023c6f31029010e021804c805f010c01c802f0f5e0044007808b05da00241be805502b617bc141824b042e0b741f294210c260bc441287f702020e1498a8061048a03c2021c1db002100b6384870b0de61bbc02140058022076c28f8011005a003c111804d008e00140834047802200b428f829d008e003c11186c10bd602ec1dc808b052e143417683c1087a06ac2a0829906a2017c1e882f1066d013602387c70505011e0178335008e01262168010801f003c008c08b00920a940088090809301dc3d3873f01420794024807723d21e947a5804d01be004400d861d07f61dd4325869d10f61b8417488af166e10d4056404980ee1e9c39f80a1009200243d291e91e960cac03881e5002200bc763882f05d21f2c01785ef049e0b940d880cf043d01c603b87a70e7e02840f291e90f4e1cfc3d2801100360fec3ba87030e021a7417482370a4622840434047833a00441654023802e14940114029a566423406392f08047008c04b802302fe0a140274023802e03dc00b861902fe162c3b4802903c6006c4738631086617d4011874b018a011c025814100c74ba4957814525c1012e06681791aed011e062874b108e019c0668141226d00a600b80eb0a4a005e03d8f0d0052064c003800501a2018c0ef8009008e005c064874b0706491c8a081470f320aca00bc04701a2018c30c804b0052064c003800503be003c00b81f301aa0c8482d9033062a0c64038922920d10346176807b800e006c18e40478036018c15282ed00c6006c99082a480533c34023817f0a5a1d1c30c9305003606540a984a3034600e40ca800703ca0bb400283e7001e433440f838b071e035c2ad80d5005213b4a044047803605fc0ca80390012001c06881e500c60bb42168005001e0e0c866804700de02dc83440678fea) (q (ReplayFast.packedGroup 5 0x13c0ab803f0041000e024805f007222d400180250862068400a801f0046237c0604015804a000c45a843126c2007c00a80e71015005645a8003003e06849f1807b26c208a40178043002a01f2001c02f0006013a012c02f00e1007e05188b500ee00bc00187a70342013a00ec7cb0da1006e02c804504523d2c21a4017896a025200ac0730095003600690888027480409991e4802341fc099908c801b4214093908c80174e0c032400980da002c07e80088017002c09280892549002e01892aa8007000c0168003002e012400f4003805e064c04e8097014202640118093032200e401e80430006006c009800d005200740a18027013e002c0088025027e353c1b8801524e100960088081179236bc2f48035004a00cc01d8235016d00d611b820102320232019c23b0592009408e930928a500960588d991015002e954928722ba467c090849f186e355442881650466002c041401d81320094943915d003a35c440c8bae804b0264008801d24e2450c2a28daf0122009200ec01d008100a60c9809d012e028404c8013001a006c0118039008602440148011011203f401980251aaa2f246d78dbd0c8e348a012c13f004900ce0018099112a0354840880b027e038a014c09d002602440c9809701420264006801b0006008c0498039007a010c0198143112a009c03680d5006a016ca0484fd005204cc83f91e5256a026c95b40298052480201ac2370e1500ce3a5806300ce211c00e8549004b1f546d8401d86e61682009c01b0006064c04e80970142026401c80430196004c048801d0066035444a874b0fea4ae425892f8803b024406580030132008c04480250e961fd495f915124f200d400e40258006225406a80248027000c0c98099013a008c04981910072010c00992712296462c95492ad006a2d3455f8b21026e0cfc1a19219256208d41199115011a020c148813c806b04fc58d8371165100765a68abf02da04e444a808e8037000c0c9809d012e028404c8191007201243bb8087003a032c38582e9003608d401a80d50cbe00cc03f802500261afc8c5806b2431009604480fd257612d4840401d8092021c0018193013a025c0508099004600e401e80430102003438587a70e020ba4171801b05921e9438f86e3105e1d4c00e8025180a057460f8c13083a2d9a012c6130f8a24bc49988271072133471681051716030c667401d81aa00ec028932901d1006e00189970f4d004e006809d094e08a401c802500260ba455c84a70035004e0068039013a009455c84a70452004c00dc0d515ca02f401d4013813a008c58d80390006006c144801322e1006e1008b0b002a) (ReplayFast.packedGroup 4 0x38001007a001c0218009001a000c056800e8007003400487c7000a000c06d80e5000e010c056801319b1000e1f280030eaa184400385230086133441a88390fe624cc32886e3015a01bc0058d810876165a006c009007a010c0028039184e2edc1f280111b1a0eec2f780151bb21f940d68c811aee02c40064015808600f46138003000a209498a8ea31bfe005466b4009800e02b43e780590006001401c87cb17be00241eb80cd0172267c41293151bfe3a8c06d80130149002601e801c8007000c0218052800b004402180c5000e0006291809d009e00243d3803d0f4a000401582e300de0164375800528f9005606d80138de60182008c0ad000d002642a8007805e000c0038011003600241b487a48023000c0598011009d003636c8054800f010c0018007001a00464538059104208fc02282610291003602c8007016601140068003006e005421a867b01ce0064405400d802a003403c812501fa421a003c003006e00540048053008e001c043804f06d2052434c801f1202506c11b8011101604b488087550026005c08f40118076004407e80892101007e174870880330214060401580b2005401f8003006e00640ab8020802b02cc001803700b20064229864128da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40148 : (runProg 6 (evenMask 217) (s40148,get4 s40148 0) p40148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h84 h92 h103 h108 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R Z6818 u92 92),(R u1 Z3 1)⟩,⟨(R u84 Z920 84),Z4378,(R (R Z7546 u108 108) u116 116),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6008 u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z141,Z3589,(R Z6995 u116 116),Z141⟩,⟨Z1139,Z4655,(R (R Z7699 u92 92) u116 116),Z1139⟩,⟨Z1845,Z5461,Z1845,Z1845⟩,⟨Z2575,Z6164,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3816,Z7133,Z354⟩,⟨(R u93 Z1287 93),(R Z4824 u72 72),(R Z7840 u116 116),(R u93 Z1287 93)⟩,⟨(R u103 Z2024 103),Z5588,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),Z6410,(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z550,(R Z4044 u72 72),Z7334,Z550⟩,⟨(R u29 Z1473 29),Z5097,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z5736,Z2232,Z2232⟩,⟨(R u64 Z3057 64),Z6562,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,(R (R Z6863 u108 108) u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z969 84),Z4443,Z7597,(R u84 Z969 84)⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨Z2440,Z6054,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7045,(R u1 Z195 1)⟩,⟨Z1165,Z4703,Z7733,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5494,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2617 113),(R Z6212 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R Z7161 u116 116),(R u1 Z408 1)⟩,⟨Z1330,(R Z4846 u72 72),Z1330,Z1330⟩,⟨(R u103 Z2061 103),Z5620,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2958,Z6442,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4150,(R Z7371 u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5127,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2254,Z5776,Z2254,Z2254⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z6602 u108 108),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z6946,(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z4528,Z7625,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R Z1788 u39 39),Z5296,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2506 113),Z6082,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3715,Z7085,Z281⟩,⟨Z1197,(R Z4766 u72 72),Z7761,Z1197⟩,⟨Z1949,Z5522,Z1949,Z1949⟩,⟨Z2754,Z6262,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z486 76),(R Z3992 u72 72),Z7235,(R u76 Z486 76)⟩,⟨Z1369,(R Z4870 u72 72),Z1369,Z1369⟩,⟨Z2145,Z5660,Z2145,Z2145⟩,⟨Z2989,Z6478,Z2989,Z2989⟩⟩,⟨⟨Z741,Z4194,(R Z7501 u92 92),Z741⟩,⟨(R u93 Z1529 93),Z5155,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),Z5841,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z6646 u108 108),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z6974,(R u1 Z100 1)⟩,⟨Z1108,Z4565,Z7662,Z1108⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R Z6126 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3758,Z7105,Z305⟩,⟨(R u84 Z1232 84),(R Z4803 u72 72),(R Z7800 u108 108),(R u84 Z1232 84)⟩,⟨Z1975,Z5546,Z1975,Z1975⟩,⟨Z2785,Z6362,Z2785,Z2785⟩⟩,⟨⟨Z512,(R Z4015 u72 72),Z7268,Z512⟩,⟨(R Z1407 u92 92),Z5061,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2184 u108 108),Z5700,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,(R Z6528 u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4324,Z7522,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1567 29),Z5209,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),Z5974,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R Z6823 u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z924 84),Z4386,Z7559,(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5241,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),Z6016,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3613,(R Z7009 u108 108),(R Z163 u12 12)⟩,⟨Z1144,Z4666,(R (R Z7706 u92 92) u116 116),Z1144⟩,⟨(R (R Z1865 u108 108) u116 116),Z5468,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2579 49),Z6186,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3825,(R Z7139 u116 116),Z360⟩,⟨Z1307,(R Z4829 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2028 103),Z5599,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),Z6418,(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨Z557,Z4131,Z7353,Z557⟩,⟨(R u93 Z1485 93),Z5104,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u108 108),Z5744,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3061,(R Z6574 u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z6889,Z35⟩,⟨Z979,Z4451,Z7602,Z979⟩,⟨Z1752,Z5266,Z1752,Z1752⟩,⟨(R u64 Z2452 64),Z6062,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7056,(R u65 Z227 65)⟩,⟨Z1172,(R Z4751 u72 72),(R Z7741 u108 108),Z1172⟩,⟨Z1925,Z5501,Z1925,Z1925⟩,⟨(R Z2652 u20 20),Z6220,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7186,(R u65 Z446 65)⟩,⟨Z1353,(R Z4852 u72 72),Z1353,Z1353⟩,⟨(R u120 Z2070 120),Z5635,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2970,Z6454,Z2970,Z2970⟩⟩,⟨⟨(R Z693 u16 16),Z4155,(R (R Z7377 u108 108) u116 116),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z5133,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2265 u12 12),Z5786,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6610,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z6950,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4535,(R Z7641 u92 92),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z5304,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2510 113),Z6096,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3725,(R Z7089 u116 116),Z291⟩,⟨Z1201,(R Z4772 u72 72),Z7774,Z1201⟩,⟨Z1962,Z5529,Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R Z6272 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z492,(R Z3999 u72 72),Z7248,Z492⟩,⟨Z1380,(R Z4883 u72 72),Z1380,Z1380⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨Z2994,Z6488,Z2994,Z2994⟩⟩,⟨⟨(R Z747 u16 16),Z4215,(R Z7505 u108 108),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5162,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z5854,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z6658 u116 116),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z6979,(R u1 Z104 1)⟩,⟨Z1117,Z4572,(R Z7669 u108 108),Z1117⟩,⟨Z1828,Z5440,Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z6134,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z317,Z3764,Z7110,Z317⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z4808 u72 72),(R Z7805 u116 116),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u103 Z2008 103),Z5554,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6372,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4025 u72 72),Z7307,(R Z533 u12 12)⟩,⟨(R Z1411 u92 92),Z5066,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2188 u108 108),Z5711,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3035,Z6540,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4330,Z7531,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5215,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2336 45),Z5984,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,Z6731,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z6841 u108 108),(R u65 Z20 65)⟩,⟨Z934,Z4403,(R Z7579 u92 92),Z934⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨(R u45 Z2395 45),Z6030,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3618,(R Z7020 u108 108),(R (R Z167 u12 12) u20 20)⟩,⟨Z1148,Z4684,(R Z7710 u92 92),Z1148⟩,⟨(R (R Z1869 u108 108) u116 116),Z5475,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2589 49),Z6196,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z369,Z3850,(R Z7145 u108 108),Z369⟩,⟨Z1316,(R Z4835 u72 72),Z1316,Z1316⟩,⟨Z2043,Z5605,Z2043,Z2043⟩,⟨(R Z2916 u61 61),(R Z6426 u116 116),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4136,Z7360,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1489 93),Z5110,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z5755,Z2241,Z2241⟩,⟨Z3067,Z6582,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z6903,(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),Z4495,Z7607,(R u84 Z1016 84)⟩,⟨Z1759,Z5274,Z1759,Z1759⟩,⟨(R (R Z2482 u108 108) u128 128),Z6069,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z247,Z3672,(R Z7061 u108 108),Z247⟩,⟨Z1181,(R Z4756 u72 72),Z7746,Z1181⟩,⟨Z1936,Z5511,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6242,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z3884,Z7207,Z465⟩,⟨(R Z1357 u92 92),(R Z4857 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2116 109),Z5644,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6462,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z708 80),Z4168,Z7489,(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z5141,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5800,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3183 u61 61),(R (R Z6630 u108 108) u116 116),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z6957,(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4544,(R Z7646 u116 116),(R u93 Z1083 93)⟩,⟨(R u103 Z1810 103),Z5420,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2514 113),Z6108,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3732,(R Z7096 u92 92),(R Z295 u72 72)⟩,⟨Z1215,(R Z4777 u72 72),(R Z7782 u116 116),Z1215⟩,⟨Z1966,Z5535,Z1966,Z1966⟩,⟨(R u120 Z2772 120),Z6280,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4006 u72 72),Z7254,(R u76 Z499 76)⟩,⟨Z1385,(R Z4889 u72 72),Z1385,Z1385⟩,⟨Z2161,Z5674,Z2161,Z2161⟩,⟨Z2998,(R Z6504 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z758 80),Z4235,Z7509,(R u80 Z758 80)⟩,⟨Z1553,Z5175,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z5954,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z6668 u116 116),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z6984 u92 92),(R u65 Z118 65)⟩,⟨Z1121,Z4600,(R Z7689 u92 92),Z1121⟩,⟨Z1832,Z5449,Z1832,Z1832⟩,⟨(R u49 Z2531 49),(R Z6142 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3774,Z7116,Z340⟩,⟨(R u29 Z1255 29),(R Z4814 u72 72),(R (R Z7818 u108 108) u116 116),(R u29 Z1255 29)⟩,⟨(R u103 Z2012 103),Z5569,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2820 120),Z6382,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4031 u72 72),Z7311,(R u76 Z541 76)⟩,⟨Z1420,Z5071,Z1420,Z1420⟩,⟨Z2199,Z5718,Z2199,Z2199⟩,⟨(R Z3048 u127 127),(R Z6546 u116 116),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4336,Z7535,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z5220,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z5992,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R Z6741 u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z6850 u116 116),(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z4416,Z7589,(R Z959 u20 20)⟩,⟨Z1730,Z5255,Z1730,Z1730⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6046,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3635,Z7040,(R u76 Z182 76)⟩,⟨Z1158,Z4699,(R (R Z7720 u92 92) u116 116),Z1158⟩,⟨(R u45 Z1880 45),Z5488,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2613 113),Z6204,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3861,Z7150,(R Z377 u16 16)⟩,⟨Z1323,(R Z4840 u72 72),Z1323,Z1323⟩,⟨(R (R Z2053 u39 39) u56 56),Z5614,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),Z6434,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4144,Z7365,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5118,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z5768,Z2247,Z2247⟩,⟨(R u64 Z3071 64),Z6590,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z6918,(R u1 Z43 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4518,(R (R Z7612 u108 108) u116 116),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1763,Z5283,Z1763,Z1763⟩,⟨(R u49 Z2495 49),(R Z6074 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z262,Z3691,Z7066,Z262⟩,⟨Z1191,(R Z4761 u72 72),(R Z7751 u108 108),Z1191⟩,⟨Z1945,Z5516,Z1945,Z1945⟩,⟨Z2734,(R Z6252 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z478,(R Z3979 u72 72),Z7219,Z478⟩,⟨Z1363,(R Z4863 u72 72),Z1363,Z1363⟩,⟨Z2133,Z5654,Z2133,Z2133⟩,⟨Z2985,(R Z6470 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z714,Z4180,Z7493,Z714⟩,⟨(R u29 Z1509 29),Z5146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2310 45),Z5808,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3207 u128 128),(R Z6638 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R Z6965 u116 116),(R u1 Z90 1)⟩,⟨Z1101,Z4553,Z7656,Z1101⟩,⟨Z1820,Z5428,Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z6120,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3738,(R Z7100 u108 108),(R Z299 u72 72)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4782 u72 72),Z7789,(R (R Z1227 u20 20) u56 56)⟩,⟨Z1971,Z5540,Z1971,Z1971⟩,⟨(R u120 Z2776 120),Z6350,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z503,(R Z4010 u72 72),Z7261,Z503⟩,⟨Z1402,(R Z4896 u72 72),Z1402,Z1402⟩,⟨Z2179,Z5688,Z2179,Z2179⟩,⟨Z3009,(R Z6514 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z807 80),Z4248,(R Z7514 u92 92),(R u80 Z807 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5181,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2328 109),Z5962,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3283 64),Z6682,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R Z6990 u92 92),(R u65 Z128 65)⟩,⟨Z1133,Z4612,(R Z7694 u92 92),Z1133⟩,⟨Z1836,Z5455,Z1836,Z1836⟩,⟨(R u113 Z2555 113),Z6150,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3797,Z7128,(R u103 Z344 103)⟩,⟨(R u29 Z1267 29),(R Z4819 u72 72),(R Z7824 u108 108),(R u29 Z1267 29)⟩,⟨(R u103 Z2020 103),Z5575,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2869 120),Z6394,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4039 u72 72),Z7315,(R u76 Z545 76)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5092,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2212,Z5723,Z2212,Z2212⟩,⟨(R u64 Z3053 64),Z6554,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z900,Z4352,Z7541,Z900⟩,⟨(R Z1627 u16 16),Z5229,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2360 109),Z6000,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,Z6766,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z6819,(R u1 Z4 1)⟩,⟨(R u84 Z921 84),Z4379,(R Z7547 u108 108),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5237,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z6010,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z148,Z3591,Z7001,Z148⟩,⟨Z1140,Z4656,(R Z7701 u92 92),Z1140⟩,⟨Z1848,Z5462,Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6178,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,Z3818,Z7135,Z356⟩,⟨(R u93 Z1292 93),(R Z4826 u72 72),Z7844,(R u93 Z1292 93)⟩,⟨(R u103 Z2025 103),Z5589,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),Z6412,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨Z551,Z4122,Z7335,Z551⟩,⟨(R u29 Z1477 29),Z5099,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2233,Z5738,Z2233,Z2233⟩,⟨(R u64 Z3058 64),Z6564,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,Z6876,(R u65 Z29 65)⟩,⟨(R u84 Z970 84),Z4447,(R Z7598 u108 108),(R u84 Z970 84)⟩,⟨Z1737,Z5262,Z1737,Z1737⟩,⟨(R u64 Z2441 64),(R Z6057 u92 92),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,Z7051,(R u1 Z201 1)⟩,⟨Z1167,Z4704,(R Z7734 u108 108),Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5496,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2626 u116 116),Z6214,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,Z7165,(R u1 Z420 1)⟩,⟨Z1332,(R Z4847 u72 72),Z1332,Z1332⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5622,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2959,Z6444,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4151,Z7372,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5129,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2256,Z5777,Z2256,Z2256⟩,⟨(R (R (R Z3102 u92 92) u108 108) u116 116),(R Z6604 u108 108),(R (R (R Z3102 u92 92) u108 108) u116 116),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z6947,(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z4531,(R Z7634 u92 92),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1789,Z5298,Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6086,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3716,Z7086,Z282⟩,⟨Z1198,(R Z4769 u72 72),(R Z7769 u108 108),Z1198⟩,⟨Z1950,Z5523,Z1950,Z1950⟩,⟨(R Z2755 u56 56),Z6264,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z488 76),(R Z3994 u72 72),(R Z7240 u92 92),(R u76 Z488 76)⟩,⟨Z1370,(R Z4871 u72 72),Z1370,Z1370⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨Z2990,Z6482,Z2990,Z2990⟩⟩,⟨⟨Z742,Z4210,Z7502,Z742⟩,⟨(R u93 Z1530 93),Z5158,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2316 109),Z5844,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z6648 u108 108),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R Z6975 u108 108),(R u1 Z101 1)⟩,⟨Z1111,Z4568,Z7663,Z1111⟩,⟨Z1825,Z5436,Z1825,Z1825⟩,⟨(R u49 Z2524 49),(R Z6128 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z306,Z3759,(R Z7107 u92 92),Z306⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z4804 u72 72),(R Z7801 u108 108),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1976,Z5548,Z1976,Z1976⟩,⟨Z2787,Z6366,Z2787,Z2787⟩⟩,⟨⟨Z524,(R Z4016 u72 72),Z7270,Z524⟩,⟨(R Z1408 u92 92),Z5062,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2185 u108 108),Z5705,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,Z6534,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4326,Z7523,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5211,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2333 45),Z5978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z6719,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R Z6831 u92 92),(R u1 Z11 1)⟩,⟨(R u84 Z925 84),Z4388,Z7569,(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6018,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3614,(R Z7010 u116 116),(R Z164 u20 20)⟩,⟨Z1145,Z4667,(R Z7707 u92 92),Z1145⟩,⟨(R Z1866 u108 108),Z5470,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2586 49),Z6188,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z363,Z3830,Z7140,Z363⟩,⟨Z1309,(R Z4831 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z5601,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),Z6420,(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨Z564,Z4132,Z7354,Z564⟩,⟨(R u93 Z1486 93),Z5106,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),Z5745,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3062,(R Z6576 u108 108),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z6890 u92 92),(R u1 Z36 1)⟩,⟨Z980,Z4452,Z7603,Z980⟩,⟨Z1753,Z5268,Z1753,Z1753⟩,⟨(R Z2457 u16 16),Z6064,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R Z7057 u92 92),(R u65 Z232 65)⟩,⟨Z1175,(R Z4753 u72 72),(R Z7742 u116 116),Z1175⟩,⟨Z1927,Z5506,Z1927,Z1927⟩,⟨(R (R Z2653 u20 20) u56 56),Z6222,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7202,(R u65 Z447 65)⟩,⟨(R Z1354 u92 92),(R Z4853 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,Z6456,Z2973,Z2973⟩⟩,⟨⟨(R Z694 u16 16),Z4156,(R Z7381 u108 108),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5136,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2266 u12 12),Z5796,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6614,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z6951,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4536,Z7643,(R u93 Z1076 93)⟩,⟨Z1799,Z5305,Z1799,Z1799⟩,⟨(R u113 Z2511 113),Z6102,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3726,Z7092,Z292⟩,⟨Z1203,(R Z4773 u72 72),(R (R Z7776 u108 108) u116 116),Z1203⟩,⟨Z1963,Z5530,Z1963,Z1963⟩,⟨(R u120 Z2764 120),Z6274,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4002 u72 72),Z7249,(R u76 Z496 76)⟩,⟨Z1382,(R Z4884 u72 72),Z1382,Z1382⟩,⟨Z2157,Z5669,Z2157,Z2157⟩,⟨Z2995,(R Z6494 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z748 u16 16),Z4216,(R Z7506 u116 116),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5163,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),Z5855,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z6660 u116 116),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,Z6980,(R u65 Z115 65)⟩,⟨Z1118,Z4584,(R Z7670 u108 108),Z1118⟩,⟨Z1829,Z5441,Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z6136,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z321,Z3765,(R Z7111 u108 108),Z321⟩,⟨(R u120 Z1242 120),(R Z4810 u72 72),(R Z7806 u116 116),(R u120 Z1242 120)⟩,⟨(R u103 Z2009 103),Z5556,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6374 u108 108),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4028 u72 72),Z7308,(R Z534 u12 12)⟩,⟨Z1412,Z5067,Z1412,Z1412⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨Z3041,(R Z6541 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4332,(R Z7532 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5216,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2337 45),(R Z5986 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,Z6736,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z6842 u116 116),(R u65 Z21 65)⟩,⟨Z936,Z4404,(R Z7580 u92 92),Z936⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6034,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3620,(R Z7025 u116 116),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1152,Z4686,(R (R (R Z7712 u92 92) u108 108) u116 116),Z1152⟩,⟨(R (R Z1870 u108 108) u116 116),Z5476,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u49 Z2590 49),Z6198,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z372,Z3854,(R Z7146 u116 116),Z372⟩,⟨Z1317,(R Z4836 u72 72),Z1317,Z1317⟩,⟨Z2045,Z5606,Z2045,Z2045⟩,⟨(R u113 Z2921 113),(R Z6428 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4138,Z7362,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1490 93),Z5112,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z5756,Z2243,Z2243⟩,⟨Z3068,Z6584,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z6905,(R u1 Z40 1)⟩,⟨(R u84 Z1018 84),Z4506,Z7608,(R u84 Z1018 84)⟩,⟨Z1760,Z5275,Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z6070,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z255,Z3675,(R Z7062 u116 116),Z255⟩,⟨Z1182,(R Z4757 u72 72),(R (R Z7748 u108 108) u116 116),Z1182⟩,⟨Z1937,Z5512,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z3885,(R Z7208 u108 108),Z466⟩,⟨(R Z1359 u92 92),(R Z4859 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6464,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z711 80),Z4170,(R Z7490 u92 92),(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),Z5142,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2298 45),Z5802,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3202,(R (R Z6632 u108 108) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z87,Z3506,Z6959,Z87⟩,⟨Z1095,Z4546,Z7652,Z1095⟩,⟨Z1815,Z5422,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6113,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3733,Z7097,(R Z296 u72 72)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4778 u72 72),(R Z7783 u116 116),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨(R u120 Z2773 120),Z6284,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4007 u72 72),Z7257,(R u76 Z500 76)⟩,⟨Z1386,(R Z4891 u72 72),Z1386,Z1386⟩,⟨Z2162,Z5675,Z2162,Z2162⟩,⟨Z2999,(R (R Z6508 u92 92) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z776,Z4243,Z7510,Z776⟩,⟨(R u29 Z1554 29),Z5176,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),Z5956,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3276 64),Z6674,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R (R Z6985 u92 92) u108 108),(R u65 Z125 65)⟩,⟨Z1124,Z4602,(R (R Z7690 u92 92) u108 108),Z1124⟩,⟨Z1833,Z5451,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6144 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3793,(R Z7118 u92 92),(R u103 Z341 103)⟩,⟨(R u29 Z1260 29),(R Z4815 u72 72),(R (R Z7819 u108 108) u116 116),(R u29 Z1260 29)⟩,⟨(R u103 Z2013 103),Z5570,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6386,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4032 u72 72),Z7312,(R u76 Z542 76)⟩,⟨Z1426,Z5088,Z1426,Z1426⟩,⟨Z2209,Z5719,Z2209,Z2209⟩,⟨(R Z3050 u127 127),(R Z6548 u116 116),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4343,Z7537,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u127 127),Z5222,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2357 109),Z5994,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,(R Z6742 u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R Z6856 u108 108),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),Z4427,(R Z7590 u108 108),(R Z960 u20 20)⟩,⟨Z1733,Z5256,Z1733,Z1733⟩,⟨(R u109 Z2421 109),Z6050,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3637,Z7041,(R u84 Z183 84)⟩,⟨Z1160,Z4700,(R (R Z7721 u92 92) u116 116),Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5489,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),(R Z6206 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,(R (R Z7152 u108 108) u116 116),(R Z378 u16 16)⟩,⟨Z1327,(R Z4842 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2057 103),Z5615,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2934 113),Z6436,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4146,Z7366,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5122,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2248,Z5771,Z2248,Z2248⟩,⟨Z3072,Z6592,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z6920,(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z4519,(R Z7614 u108 108),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R u49 Z2496 49),(R Z6076 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z263,Z3707,Z7082,Z263⟩,⟨Z1193,(R Z4762 u72 72),(R Z7754 u116 116),Z1193⟩,⟨Z1946,Z5518,Z1946,Z1946⟩,⟨Z2743,Z6256,Z2743,Z2743⟩⟩,⟨⟨(R Z480 u12 12),(R Z3983 u72 72),(R Z7227 u92 92),(R Z480 u12 12)⟩,⟨Z1364,(R Z4865 u72 72),Z1364,Z1364⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨Z2986,(R Z6472 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z715,Z4182,(R Z7494 u108 108),Z715⟩,⟨(R u29 Z1510 29),Z5148,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5809,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3208 u128 128),(R Z6640 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R Z6971 u92 92),(R u1 Z91 1)⟩,⟨Z1102,Z4554,Z7657,Z1102⟩,⟨Z1821,Z5429,Z1821,Z1821⟩,⟨(R u113 Z2519 113),Z6121,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3739,(R Z7101 u116 116),Z300⟩,⟨(R u84 Z1228 84),(R Z4799 u72 72),Z7792,(R u84 Z1228 84)⟩,⟨Z1972,Z5542,Z1972,Z1972⟩,⟨Z2777,Z6354,Z2777,Z2777⟩⟩,⟨⟨Z504,(R Z4011 u72 72),Z7263,Z504⟩,⟨Z1403,(R Z4901 u72 72),Z1403,Z1403⟩,⟨Z2180,Z5693,Z2180,Z2180⟩,⟨(R u63 Z3012 63),(R Z6516 u92 92),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4314,(R (R Z7515 u92 92) u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1564 29),Z5184,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,Z5964,Z2329,Z2329⟩,⟨(R u64 (R Z3290 u56 56) 64),Z6684,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z6992,(R u65 Z129 65)⟩,⟨Z1134,Z4615,(R Z7695 u92 92),Z1134⟩,⟨Z1837,Z5457,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6154,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3799,Z7129,(R u103 Z345 103)⟩,⟨Z1278,(R Z4820 u72 72),(R Z7825 u108 108),Z1278⟩,⟨(R u103 Z2021 103),Z5578,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2870 120),Z6402,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4040 u72 72),Z7318,(R u76 Z546 76)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5093,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2215,Z5732,Z2215,Z2215⟩,⟨Z3054,Z6556,Z3054,Z3054⟩⟩,⟨⟨(R Z904 u20 20),Z4359,Z7542,(R Z904 u20 20)⟩,⟨(R u80 Z1640 80),Z5230,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2361 109),(R Z6002 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,Z6770,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z6821,(R u1 Z5 1)⟩,⟨(R u84 Z922 84),Z4382,(R Z7550 u108 108),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5238,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2381,Z6012,Z2381,Z2381⟩⟩,⟨⟨Z154,Z3594,(R Z7002 u108 108),Z154⟩,⟨Z1142,Z4663,(R Z7703 u92 92),Z1142⟩,⟨Z1851,Z5464,Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z6182,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z357,Z3821,Z7137,Z357⟩,⟨(R u93 Z1293 93),(R Z4827 u72 72),Z7846,(R u93 Z1293 93)⟩,⟨(R u103 Z2026 103),Z5593,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 (R Z2889 u116 116) 120),Z6414,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z554,Z4123,(R Z7344 u92 92),Z554⟩,⟨(R (R u29 Z1483 29) u61 61),Z5100,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2235,Z5740,Z2235,Z2235⟩,⟨(R u64 Z3059 64),Z6570,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z6887,(R u65 Z30 65)⟩,⟨(R u84 Z971 84),Z4449,(R Z7599 u116 116),(R u84 Z971 84)⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨Z2446,(R Z6058 u92 92),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z221 65),Z3645,Z7054,(R u65 Z221 65)⟩,⟨Z1169,Z4722,(R Z7735 u116 116),Z1169⟩,⟨(R u109 Z1917 109),Z5497,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6216,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3877,Z7174,(R u65 Z434 65)⟩,⟨Z1342,(R Z4849 u72 72),Z1342,Z1342⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5623,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2962,(R Z6450 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z671,Z4152,Z7373,Z671⟩,⟨(R u93 Z1499 93),Z5131,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2259,Z5780,Z2259,Z2259⟩,⟨(R (R (R (R Z3103 u92 92) u108 108) u116 116) u128 128),(R Z6606 u116 116),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u128 128),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z6948 u92 92),(R u65 Z65 65)⟩,⟨Z1042,Z4532,(R Z7635 u92 92),Z1042⟩,⟨(R u103 Z1796 103),Z5300,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2508 113),Z6092,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3718,Z7087,Z283⟩,⟨Z1199,(R Z4770 u72 72),(R Z7770 u116 116),Z1199⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨(R Z2757 u56 56),(R Z6268 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z489 76),(R Z3996 u72 72),(R (R Z7241 u92 92) u108 108),(R u76 Z489 76)⟩,⟨Z1374,(R Z4873 u72 72),Z1374,Z1374⟩,⟨Z2151,Z5665,Z2151,Z2151⟩,⟨Z2991,Z6484,Z2991,Z2991⟩⟩,⟨⟨(R Z745 u16 16),Z4211,Z7503,(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),Z5159,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),Z5845,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6654 u116 116),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,(R Z6976 u116 116),(R u1 Z102 1)⟩,⟨Z1114,Z4570,Z7665,Z1114⟩,⟨Z1826,Z5437,Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z6130,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3761,Z7108,Z308⟩,⟨(R u120 Z1236 120),(R Z4806 u72 72),(R Z7803 u116 116),(R u120 Z1236 120)⟩,⟨(R u103 Z2004 103),Z5549,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u63 Z2802 63),Z6368,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z529,(R Z4023 u72 72),(R (R Z7272 u108 108) u116 116),Z529⟩,⟨(R Z1409 u92 92),Z5063,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2186 u108 108),Z5708,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3033,Z6536,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4327,(R Z7524 u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5212,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2334 45),Z5980,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R Z6720 u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z6839,(R u1 Z18 1)⟩,⟨Z926,Z4400,Z7570,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2386 45),Z6020,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3615,(R (R Z7016 u108 108) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1146,Z4675,(R Z7708 u92 92),Z1146⟩,⟨(R Z1867 u116 116),Z5471,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2587 49),(R Z6192 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z365,Z3833,Z7141,Z365⟩,⟨Z1310,(R Z4832 u72 72),Z1310,Z1310⟩,⟨Z2030,Z5602,Z2030,Z2030⟩,⟨Z2893,(R Z6422 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4134,(R Z7355 u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1487 93),Z5108,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2239 u108 108),Z5750,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3063 64),(R Z6578 u116 116),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z6893,(R u1 Z37 1)⟩,⟨Z981,Z4471,(R Z7605 u108 108),Z981⟩,⟨Z1755,Z5271,Z1755,Z1755⟩,⟨(R u80 Z2470 80),Z6066,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,Z7059,(R u65 Z233 65)⟩,⟨Z1177,(R Z4754 u72 72),Z7743,Z1177⟩,⟨Z1931,Z5509,Z1931,Z1931⟩,⟨(R (R Z2654 u20 20) u56 56),Z6226,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z455,Z3881,(R Z7204 u92 92),Z455⟩,⟨(R Z1355 u92 92),(R Z4854 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2110 109),Z5640,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,Z6458,Z2975,Z2975⟩⟩,⟨⟨(R Z695 u16 16),Z4163,(R Z7386 u116 116),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5138,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2267 u12 12),Z5797,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6616,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R Z6952 u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4541,Z7644,(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z5310,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z6104,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3729,Z7093,Z293⟩,⟨Z1204,(R Z4774 u72 72),(R Z7778 u108 108),Z1204⟩,⟨Z1964,Z5532,Z1964,Z1964⟩,⟨Z2770,Z6276,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z497 76),(R Z4003 u72 72),(R Z7250 u108 108),(R u76 Z497 76)⟩,⟨Z1383,(R Z4886 u72 72),Z1383,Z1383⟩,⟨Z2158,Z5670,Z2158,Z2158⟩,⟨Z2996,(R Z6496 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z750,Z4219,Z7507,Z750⟩,⟨(R u93 Z1535 93),Z5172,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2321 109),Z5860,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z6664 u116 116),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R Z6982 u92 92),(R u65 Z116 65)⟩,⟨Z1119,Z4595,Z7680,Z1119⟩,⟨Z1830,Z5443,Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z6138,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z7112 u116 116),(R Z323 u39 39)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R Z4811 u72 72),Z7810,(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u103 Z2010 103),Z5557,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2817 120),(R Z6376 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4029 u72 72),(R Z7309 u92 92),(R Z536 u12 12)⟩,⟨Z1414,Z5068,Z1414,Z1414⟩,⟨Z2197,Z5714,Z2197,Z2197⟩,⟨(R Z3046 u127 127),(R Z6542 u108 108),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4334,(R Z7533 u116 116),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5217,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),(R Z5988 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,(R Z6737 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z6848,(R u65 Z22 65)⟩,⟨(R Z957 u20 20),Z4414,(R Z7586 u92 92),(R Z957 u20 20)⟩,⟨Z1725,Z5252,Z1725,Z1725⟩,⟨(R u109 Z2409 109),Z6036,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3632,Z7029,(R u76 Z176 76)⟩,⟨Z1154,Z4697,(R (R Z7715 u92 92) u108 108),Z1154⟩,⟨Z1871,Z5478,Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3855,Z7148,(R Z374 u16 16)⟩,⟨Z1321,(R Z4838 u72 72),Z1321,Z1321⟩,⟨Z2048,Z5608,Z2048,Z2048⟩,⟨(R u113 Z2927 113),Z6430,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4142,(R Z7363 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1491 93),Z5113,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2244,Z5758,Z2244,Z2244⟩,⟨(R u64 Z3069 64),Z6586,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z6906 u92 92),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),Z4515,Z7609,(R u84 Z1021 84)⟩,⟨Z1761,Z5280,Z1761,Z1761⟩,⟨(R u49 Z2491 49),Z6072,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z257,Z3677,Z7063,Z257⟩,⟨Z1184,(R Z4758 u72 72),(R Z7749 u108 108),Z1184⟩,⟨Z1940,Z5514,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6246,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z476,Z3892,(R Z7209 u116 116),Z476⟩,⟨Z1360,(R Z4861 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5650,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2983,(R Z6466 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u80 Z712 80),Z4171,Z7491,(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),Z5143,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2299 45),Z5804,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),(R Z6634 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R Z6960 u92 92),Z88⟩,⟨Z1096,Z4547,(R Z7653 u108 108),Z1096⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6114,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3735,Z7098,(R Z297 u72 72)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4779 u72 72),(R Z7784 u116 116),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R u120 Z2774 120),Z6286,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4008 u72 72),(R Z7258 u108 108),(R u76 Z501 76)⟩,⟨Z1400,(R Z4892 u72 72),Z1400,Z1400⟩,⟨Z2170,Z5677,Z2170,Z2170⟩,⟨(R u63 Z3005 63),(R (R Z6510 u92 92) u116 116),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4246,(R Z7512 u92 92),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1555 29),Z5178,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2325 109),Z5958,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3277 64),Z6678,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z6987 u92 92),(R u65 Z126 65)⟩,⟨Z1128,Z4603,(R (R Z7691 u92 92) u116 116),Z1128⟩,⟨Z1834,Z5452,Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z6146 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3794,(R Z7119 u92 92),(R u103 Z342 103)⟩,⟨(R u29 Z1261 29),(R Z4816 u72 72),(R (R Z7820 u108 108) u116 116),(R u29 Z1261 29)⟩,⟨(R u103 Z2015 103),Z5572,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),Z6390,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4037 u72 72),(R Z7313 u108 108),(R u76 Z543 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5089,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2210,Z5720,Z2210,Z2210⟩,⟨(R Z3051 u127 127),Z6550,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4350,(R Z7539 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R u109 Z2358 109),Z5996,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,Z6752,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R Z6857 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z967 84),Z4428,(R Z7591 u116 116),(R u84 Z967 84)⟩,⟨Z1734,Z5258,Z1734,Z1734⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6052,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3639,Z7043,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1161,Z4701,(R Z7725 u92 92),Z1161⟩,⟨(R u109 Z1905 109),Z5491,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R Z6208 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,(R Z7154 u108 108),(R Z379 u16 16)⟩,⟨Z1328,(R Z4843 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2058 103),Z5618,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,Z6438,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4147,Z7368,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5124,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2250,Z5772,Z2250,Z2250⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z6594,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z6921 u92 92),(R u1 Z45 1)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4520,(R Z7616 u108 108),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1786 u39 39),Z5293,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2497 49),(R Z6078 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3708,Z7083,Z267⟩,⟨Z1195,(R Z4763 u72 72),(R Z7756 u116 116),Z1195⟩,⟨Z1947,Z5519,Z1947,Z1947⟩,⟨Z2744,Z6258,Z2744,Z2744⟩⟩,⟨⟨(R Z481 u12 12),(R Z3990 u72 72),Z7229,(R Z481 u12 12)⟩,⟨Z1366,(R Z4866 u72 72),Z1366,Z1366⟩,⟨Z2138,Z5657,Z2138,Z2138⟩,⟨Z2987,Z6474,Z2987,Z2987⟩⟩,⟨⟨Z722,Z4183,(R Z7495 u116 116),Z722⟩,⟨(R u93 Z1527 93),Z5150,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),Z5814,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z6642 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z6972,(R u1 Z92 1)⟩,⟨Z1105,Z4555,(R Z7660 u108 108),Z1105⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z6122,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3741,Z7103,Z302⟩,⟨Z1229,(R Z4800 u72 72),(R (R Z7797 u108 108) u116 116),Z1229⟩,⟨Z1973,Z5544,Z1973,Z1973⟩,⟨Z2778,Z6356,Z2778,Z2778⟩⟩,⟨⟨Z505,(R Z4012 u72 72),(R Z7265 u108 108),Z505⟩,⟨Z1404,Z5058,Z1404,Z1404⟩,⟨Z2182,Z5695,Z2182,Z2182⟩,⟨(R u63 Z3018 63),(R Z6520 u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4316,(R (R Z7516 u92 92) u116 116),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1565 29),Z5185,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),Z5966,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3586,Z6993,(R u65 Z130 65)⟩,⟨Z1135,Z4616,(R Z7697 u92 92),Z1135⟩,⟨Z1838,Z5458,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3800,(R Z7130 u108 108),(R u103 Z346 103)⟩,⟨(R u93 Z1281 93),(R Z4821 u72 72),(R Z7830 u108 108),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5579,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2876 120),Z6404,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4042 u72 72),Z7323,(R u76 Z547 76)⟩,⟨(R u29 Z1469 29),Z5095,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z5733,Z2229,Z2229⟩,⟨Z3055,Z6558,Z3055,Z3055⟩⟩,⟨⟨(R Z906 u20 20),Z4362,Z7543,(R Z906 u20 20)⟩,⟨(R u80 Z1646 80),Z5232,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2362 109),(R Z6004 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R Z6822 u108 108),(R u1 Z9 1)⟩,⟨(R u84 Z923 84),Z4384,(R Z7555 u116 116),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2382,Z6014,Z2382,Z2382⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3595,(R Z7003 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨Z1143,Z4664,(R (R Z7705 u92 92) u108 108),Z1143⟩,⟨Z1857,Z5466,Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z359,Z3823,(R Z7138 u108 108),Z359⟩,⟨Z1304,(R Z4828 u72 72),Z1304,Z1304⟩,⟨(R u103 Z2027 103),Z5598,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6416,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z556,Z4130,(R Z7345 u92 92),Z556⟩,⟨(R u93 Z1484 93),Z5102,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u108 108),Z5741,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3060,Z6572,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z6888,(R u65 Z34 65)⟩,⟨(R u84 Z972 84),Z4450,Z7601,(R u84 Z972 84)⟩,⟨Z1750,Z5265,Z1750,Z1750⟩,⟨(R u64 Z2447 64),(R Z6060 u92 92),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,Z7055,(R u65 Z226 65)⟩,⟨Z1170,Z4723,Z7737,Z1170⟩,⟨Z1924,Z5500,Z1924,Z1924⟩,⟨(R (R Z2651 u20 20) u56 56),Z6218,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7180,(R u65 Z441 65)⟩,⟨Z1351,(R Z4850 u72 72),Z1351,Z1351⟩,⟨(R u120 Z2068 120),Z5633,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2965,(R Z6452 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z692 u16 16),Z4154,Z7374,(R Z692 u16 16)⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨(R Z2264 u12 12),Z5781,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R (R (R Z3104 u92 92) u108 108) u116 116) u128 128),(R Z6608 u116 116),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u128 128),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z6949,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4534,(R Z7640 u92 92),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),Z5301,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2509 113),Z6094,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3719,(R Z7088 u108 108),Z290⟩,⟨Z1200,(R Z4771 u72 72),Z7772,Z1200⟩,⟨Z1961,Z5527,Z1961,Z1961⟩,⟨(R u120 Z2762 120),(R Z6270 u116 116),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z491,(R Z3998 u72 72),(R Z7246 u92 92),Z491⟩,⟨Z1376,(R Z4874 u72 72),Z1376,Z1376⟩,⟨Z2152,Z5666,Z2152,Z2152⟩,⟨Z2993,Z6486,Z2993,Z2993⟩⟩,⟨⟨(R Z746 u16 16),Z4214,Z7504,(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z5160,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),Z5850,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R Z6656 u116 116),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,Z6978,(R u1 Z103 1)⟩,⟨Z1116,Z4571,(R (R Z7667 u108 108) u116 116),Z1116⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R u49 Z2526 49),Z6132,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3763,Z7109,Z314⟩,⟨(R u84 Z1238 84),(R Z4807 u72 72),(R Z7804 u116 116),(R u84 Z1238 84)⟩,⟨(R u103 Z2007 103),Z5552,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u63 Z2805 63),Z6370,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z531,(R Z4024 u72 72),Z7285,Z531⟩,⟨(R Z1410 u92 92),Z5064,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2187,Z5710,Z2187,Z2187⟩,⟨Z3034,Z6538,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4328,(R Z7525 u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2335 45),Z5982,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z6723,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,Z6840,(R u65 Z19 65)⟩,⟨Z927,Z4402,(R Z7571 u108 108),Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5245,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6024,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3617,(R Z7017 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨Z1147,Z4676,(R Z7709 u92 92),Z1147⟩,⟨(R (R Z1868 u108 108) u116 116),Z5474,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u49 Z2588 49),Z6194,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3843,Z7143,Z366⟩,⟨Z1315,(R Z4833 u72 72),Z1315,Z1315⟩,⟨Z2041,Z5603,Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R Z6424 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z593 76),Z4135,(R Z7356 u116 116),(R u76 Z593 76)⟩,⟨(R u93 Z1488 93),Z5109,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2240 u108 108),Z5754,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3066,(R Z6580 u116 116),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6899,(R u1 Z38 1)⟩,⟨Z988,Z4472,(R Z7606 u116 116),Z988⟩,⟨Z1756,Z5272,Z1756,Z1756⟩,⟨(R u80 Z2476 80),Z6068,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z244,Z3671,Z7060,Z244⟩,⟨Z1180,(R Z4755 u72 72),Z7745,Z1180⟩,⟨Z1934,Z5510,Z1934,Z1934⟩,⟨Z2681,Z6228,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3882,Z7206,Z459⟩,⟨(R Z1356 u92 92),(R Z4856 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2115 109),Z5641,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,Z6460,Z2976,Z2976⟩⟩,⟨⟨Z696,Z4167,Z7390,Z696⟩,⟨(R u29 Z1504 29),Z5139,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2268 u12 12),Z5799,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3158,Z6624,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z6953 u116 116),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4543,(R Z7645 u108 108),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z5418,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z6106,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3730,Z7095,(R Z294 u72 72)⟩,⟨Z1209,(R Z4775 u72 72),(R Z7780 u108 108),Z1209⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨(R u120 Z2771 120),Z6278,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4004 u72 72),(R Z7251 u116 116),(R u76 Z498 76)⟩,⟨Z1384,(R Z4887 u72 72),Z1384,Z1384⟩,⟨Z2159,Z5673,Z2159,Z2159⟩,⟨Z2997,(R Z6500 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z755 80),Z4227,Z7508,(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),Z5173,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z5866,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z6666 u116 116),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R Z6983 u92 92),(R u65 Z117 65)⟩,⟨Z1120,Z4599,(R Z7688 u92 92),Z1120⟩,⟨Z1831,Z5448,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6140,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3773,Z7114,(R Z326 u39 39)⟩,⟨Z1254,(R Z4813 u72 72),Z7813,Z1254⟩,⟨(R u103 Z2011 103),Z5567,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6378 u116 116),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4030 u72 72),Z7310,(R u76 Z539 76)⟩,⟨Z1417,Z5070,Z1417,Z1417⟩,⟨Z2198,Z5715,Z2198,Z2198⟩,⟨(R Z3047 u127 127),(R Z6544 u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4335,Z7534,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5219,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),Z5990,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3327,Z6740,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z6849 u108 108),(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z4415,Z7588,(R Z958 u20 20)⟩,⟨Z1729,Z5253,Z1729,Z1729⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6038,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3633,Z7039,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1155,Z4698,(R (R Z7716 u92 92) u108 108),Z1155⟩,⟨(R u45 Z1879 45),Z5479,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2612 113),Z6202,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3857,Z7149,(R Z375 u16 16)⟩,⟨Z1322,(R Z4839 u72 72),Z1322,Z1322⟩,⟨(R (R Z2051 u39 39) u56 56),Z5612,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u113 Z2928 113),Z6432,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4143,(R Z7364 u116 116),Z618⟩,⟨(R u93 Z1492 93),Z5116,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2245,Z5759,Z2245,Z2245⟩,⟨(R u64 Z3070 64),Z6588,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z6909,(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),Z4516,Z7610,(R u84 Z1027 84)⟩,⟨Z1762,Z5282,Z1762,Z1762⟩,⟨(R u49 Z2492 49),(R Z6073 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z261,Z3689,Z7064,Z261⟩,⟨Z1186,(R Z4759 u72 72),(R Z7750 u108 108),Z1186⟩,⟨Z1943,Z5515,Z1943,Z1943⟩,⟨Z2731,Z6248,Z2731,Z2731⟩⟩,⟨⟨Z477,(R Z3978 u72 72),Z7218,Z477⟩,⟨Z1362,(R Z4862 u72 72),Z1362,Z1362⟩,⟨(R u109 Z2128 109),Z5653,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2984,(R Z6468 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u80 Z713 80),Z4179,Z7492,(R u80 Z713 80)⟩,⟨(R u29 Z1508 29),Z5145,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),Z5805,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3206 u128 128),(R Z6636 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z6961,(R u1 Z89 1)⟩,⟨Z1099,Z4548,(R Z7654 u116 116),Z1099⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z6118,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3737,Z7099,Z298⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4781 u72 72),(R Z7785 u116 116),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1969,Z5539,Z1969,Z1969⟩,⟨(R u120 Z2775 120),Z6288,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z502,(R Z4009 u72 72),(R Z7259 u116 116),Z502⟩,⟨Z1401,(R Z4895 u72 72),Z1401,Z1401⟩,⟨Z2171,Z5678,Z2171,Z2171⟩,⟨(R u63 Z3006 63),(R (R Z6512 u92 92) u116 116),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 Z806 80),Z4247,(R Z7513 u92 92),(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),Z5180,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),Z5960,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3280 64),Z6680,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R Z6989 u92 92),(R u65 Z127 65)⟩,⟨Z1132,Z4611,(R Z7692 u92 92),Z1132⟩,⟨Z1835,Z5454,Z1835,Z1835⟩,⟨(R u113 Z2554 113),(R Z6148 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3795,(R Z7120 u92 92),Z343⟩,⟨(R u29 Z1266 29),(R Z4817 u72 72),(R (R Z7821 u108 108) u116 116),(R u29 Z1266 29)⟩,⟨(R u103 Z2016 103),Z5574,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),Z6393,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4038 u72 72),(R Z7314 u116 116),(R u76 Z544 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5091,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2211,Z5722,Z2211,Z2211⟩,⟨Z3052,Z6552,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4351,(R Z7540 u116 116),Z883⟩,⟨(R u64 Z1624 64),Z5225,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2359 109),Z5998,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,Z6756,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,Z6860,(R u65 Z27 65)⟩,⟨(R u84 Z968 84),Z4435,Z7595,(R u84 Z968 84)⟩,⟨Z1735,Z5259,Z1735,Z1735⟩,⟨Z2435,Z6053,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3641,Z7044,Z194⟩,⟨Z1164,Z4702,(R Z7730 u92 92),Z1164⟩,⟨(R u109 Z1906 109),Z5492,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R Z6210 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3873,(R Z7156 u108 108),Z406⟩,⟨Z1329,(R Z4844 u72 72),Z1329,Z1329⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5619,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2946,Z6440,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4148,(R Z7370 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5125,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2253,Z5774,Z2253,Z2253⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),Z6596,(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z6922,(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z4527,(R Z7621 u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R Z1787 u39 39),Z5295,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2505 49),(R Z6080 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3710,(R Z7084 u92 92),Z270⟩,⟨Z1196,(R Z4765 u72 72),Z7760,Z1196⟩,⟨Z1948,Z5521,Z1948,Z1948⟩,⟨Z2753,Z6260,Z2753,Z2753⟩⟩,⟨⟨(R Z483 u12 12),(R Z3991 u72 72),Z7230,(R Z483 u12 12)⟩,⟨Z1368,(R Z4869 u72 72),Z1368,Z1368⟩,⟨Z2140,Z5658,Z2140,Z2140⟩,⟨Z2988,Z6476,Z2988,Z2988⟩⟩,⟨⟨Z724,Z4184,Z7499,Z724⟩,⟨(R u93 Z1528 93),Z5152,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z5840,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6644 u108 108),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,Z6973,(R u1 Z99 1)⟩,⟨Z1107,Z4556,(R Z7661 u116 116),Z1107⟩,⟨Z1823,Z5433,Z1823,Z1823⟩,⟨Z2522,Z6124,Z2522,Z2522⟩⟩,⟨⟨Z303,Z3756,Z7104,Z303⟩,⟨(R u120 Z1231 120),(R Z4802 u72 72),(R Z7798 u108 108),(R u120 Z1231 120)⟩,⟨Z1974,Z5545,Z1974,Z1974⟩,⟨Z2780,(R Z6358 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z510,(R Z4014 u72 72),(R Z7266 u116 116),Z510⟩,⟨Z1406,Z5060,Z1406,Z1406⟩,⟨(R Z2183 u108 108),Z5699,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3023,(R Z6524 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4318,(R Z7520 u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5190,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2331 45),Z5968,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3587,(R Z6994 u108 108),Z139⟩,⟨Z1137,Z4652,(R (R Z7698 u92 92) u108 108),Z1137⟩,⟨Z1840,Z5459,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6160,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3813,(R Z7131 u116 116),(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4823 u72 72),(R Z7835 u116 116),(R u93 Z1286 93)⟩,⟨(R u103 Z2023 103),Z5584,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2882 120),(R Z6408 u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4043 u72 72),Z7324,(R u76 Z548 76)⟩,⟨(R u29 Z1470 29),Z5096,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z5735,Z2230,Z2230⟩,⟨Z3056,Z6560,Z3056,Z3056⟩⟩,⟨⟨(R Z907 u20 20),Z4363,Z7544,(R Z907 u20 20)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5233,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u109 Z2363 109),(R Z6006 u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3355,Z6809,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40148 ok40148)
