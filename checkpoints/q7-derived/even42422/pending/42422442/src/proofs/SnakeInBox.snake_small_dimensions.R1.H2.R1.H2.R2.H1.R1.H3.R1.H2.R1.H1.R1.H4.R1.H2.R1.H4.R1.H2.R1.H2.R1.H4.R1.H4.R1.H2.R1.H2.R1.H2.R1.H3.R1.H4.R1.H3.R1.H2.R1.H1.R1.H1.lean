import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s31817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 882795691481956388) (lf 57349)) (node (lf 119307280490633) (lf 6641539514444890226704) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 1130511267736879112) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 1130534364192292972) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13745036271623) (lf 123158389325859) (lf 972891882009526342) (lf 13745036271623)) (node (lf 10846928735012479320070) (lf 7379508360984463310872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 16845537300) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 78074720927756) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 10469531676) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049810471) (lf 7084324430306089467934) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855843971214) (lf 15973179502) (lf 130855843971214) (lf 130855843971214)) (node (lf 134706483601589) (lf 972874286467776532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509573) (lf 1008913530995081268) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 8264961095818015064110) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 138001863180344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 108863462883376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3293515) (lf 1062968270321975332) (lf 1597579)) (node (lf 10478164998020038606868) (lf 7379481334988652527632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 10403020812) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 9002677715489687502856) (lf 942181) (lf 942181))) (node (node (lf 10268778629) (lf 878307490117713936) (lf 10268778629) (lf 10268778629)) (node (lf 15637733513) (lf 123155503644696) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125765) (lf 1130534358286712852) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241481) (lf 6125057699778824273932) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745353871) (lf 963877533244899358) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 98966650126366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206673) (lf 891802896575283236) (lf 15101206673) (lf 15101206673)) (node (lf 17249001717) (lf 738672806019235862) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670533) (lf 954868679756480547) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 100067638165556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368585) (lf 1130517868833275972) (lf 14564368585) (lf 14564368585)) (node (lf 3473693) (lf 16509747256) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 972891880533131312) (lf 10000343173)) (node (lf 999886538786652302) (lf 105562780467216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304816) (lf 1071941932861472780) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 130851011411976) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 734173610880778264) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 8264916049926136627228) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 1044920335768289302) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605734408) (lf 954857689941966892) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879702673) (lf 123155906297886) (lf 11879702673) (lf 11879702673)) (node (lf 119311307530389) (lf 1130517866820010022) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 972886381230080022) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 1008922877850550356) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937314840) (lf 109963377180726) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 17181491270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3162487) (lf 1062963868517138488) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 6420178589958019465240) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 1130511268139532302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 7379562406379015110684) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611341) (lf 2056248) (lf 15906611341) (lf 15906611341)) (node (lf 1657385143260479568) (lf 1153051256509267982) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1204243) (lf 954870335063883822) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672326) (lf 891809493645049904) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326211) (lf 134151425392676) (lf 3326211) (lf 3326211))) (node (node (lf 7895918115861830975622) (lf 6641512492847125954576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130534362313244752) (lf 14832803997) (lf 14832803997)) (node (lf 3178809) (lf 134156257230956) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1062939679261130788) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 7822131135164449013776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 1130517864806744072) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 1130538762373087342) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 1062968272603676742) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 7822239225953552613400) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 1130500273425743892) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 783715955963707422) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223433) (lf 16509747227) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 91269531746326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 8265006131814288850990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 138002668585016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408145) (lf 130853695766576) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1153051257985663012) (lf 1089541)) (node (lf 990878240020267148) (lf 7084360451406527102992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 792718755963994124) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7674521149379438624776) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 954842291477438480) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637815433) (lf 7084261378811794538524) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035271) (lf 16845553686) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 8560027917512914272268) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719405) (lf 7379562407478526738462) (lf 3288719405) (lf 3288719405)) (node (lf 16309199059) (lf 1044925283906158628) (lf 16309199059) (lf 16309199059)) (node (lf 17249001689) (lf 8560027923010472411158) (lf 17249001689) (lf 17249001689))) (node (node (lf 7822230220957885309074) (lf 1008911880586788928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 105565196386356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272217) (lf 1130531062973005892) (lf 15101272217) (lf 15101272217)) (node (lf 3408159) (lf 14497120324) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 140751985311792) (lf 11074117765)) (node (lf 1335331) (lf 8265096187314162008080) (lf 1335331) (lf 1335331)) (node (lf 140750441922736) (lf 698140415144149006) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 783709902542848024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 7084333436405832597532) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1130534358420930582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911023) (lf 135249460641806) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316511015049) (lf 1008900885470511148) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 7379481350381815316524) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1130531060959739942) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711431637323710524) (lf 1153049058022850582) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100615985504407) (lf 1008923977362178134) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 117659958689846) (lf 516139) (lf 516139)) (node (lf 1126021967398977690) (lf 1130534361642156102) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3326247) (lf 130855843250256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3342711) (lf 1071986461069115448) (lf 9597689991)) (node (lf 11611185285) (lf 86871619387416) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 118757658837006) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 972886380290555912) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246853) (lf 774708756574732316) (lf 10537246853) (lf 10537246853)) (node (lf 8707709976289488486564) (lf 105563585773596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129757137731724) (lf 13288128539) (lf 129757137731724) (lf 129757137731724)) (node (lf 7986913395) (lf 9932570644) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 8265096202707324796972) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 118759068229680) (lf 135804250415315) (lf 135804250415315)) (node (lf 3482023) (lf 11140530214) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 7822104113566684741648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 698136016694919176) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 127557845606504) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 17181818990) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7305793448880598712356) (lf 1335429)) (node (lf 253979) (lf 6715389541134645952528) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1071941932593037320) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 76974940848136) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 84122371432583) (lf 878296495001272336) (lf 8707908152260916215888) (lf 84122371432583)) (node (lf 100617059360903) (lf 8265006119719660945432) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1130512368053829652) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 108861046964236) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 819741998096760862) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221903) (lf 7895990176750040891422) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791027728) (lf 2097307) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13798700558169410289718) (lf 108861718052886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136283283) (lf 954863187500105782) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 8265096203806836424750) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 138004547862584) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 13153894456) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 118759067418672) (lf 4630585349)) (node (lf 1302559) (lf 98965710602256) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 1130511268005314572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 96766150443016) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 1138699) (lf 1138699)) (node (lf 127555161342088) (lf 8264852999531353325596) (lf 127555161342088) (lf 127555161342088)) (node (lf 128106595147913) (lf 1130500273559961622) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764565946538) (lf 90169483231246) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 44533509398543) (lf 810742494416699427) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 7822320294045380313118) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 792724804284579878) (lf 16309182611) (lf 16309182611)) (node (lf 16443580633) (lf 6494001593950499291158) (lf 16443580633) (lf 16443580633))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 8265096207105371308084) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 1098986071620747332) (lf 761883) (lf 761883)) (node (lf 3522847) (lf 17181474884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1153051258790969392) (lf 13221798021)) (node (lf 417827) (lf 5829873772398985314328) (lf 417827) (lf 417827)) (node (lf 581699) (lf 738675560569667598) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1153018270757289992) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 819744752580083736) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 95667980976156) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513093) (lf 11007123492) (lf 15906513093) (lf 15906513093)) (node (lf 7449976881) (lf 738668407972724750) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697043081) (lf 11543273516) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1098969578946330662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 11006312484) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 8265096213702441074752) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 140750777180230) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 15839461484) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 972891881875308612) (lf 10134610055)) (node (lf 15369281669) (lf 7379472332187444281368) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1062934733740933134) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 8265096193911231774748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027382927) (lf 16846028880) (lf 14027382927) (lf 14027382927)) (node (lf 9224480056519836713138) (lf 14496727060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1062946279485440048) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 14496874534) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 6346382602065745772560) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 10402988040) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 138004682965102) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 7231871364596804927524) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 8560181053094384680996) (lf 1335431)) (node (lf 1269899) (lf 94567664025616) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 140754333794312) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 666607515399782408) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370119) (lf 810727102260609040) (lf 1153051260938453072) (lf 110511187370119)) (node (lf 11208532105) (lf 8265096191712208519192) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 138003206012948) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 129751768203276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 954852741804097566) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 7379508364282998194206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 792723704772952100) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 130851950936086) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 123156980039726) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441666201) (lf 17181139000) (lf 119311441666201) (lf 119311441666201)) (node (lf 3424537) (lf 15570108472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 8707746005082144538672) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 100065222246416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 1044920335097200652) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 114358336749576) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 9664225296) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 6715389547731715719196) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1130512368188047382) (lf 128106595131529) (lf 128106595131529)) (node (lf 892973) (lf 107761669537806) (lf 892973) (lf 892973))) (node (node (lf 44533509398537) (lf 819749693805658147) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 8265096195010743402526) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879364) (lf 1130511269750145062) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135256306680024) (lf 9076590800270807924758) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558553) (lf 7896071254737473241142) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 936857584546742342) (lf 1810643) (lf 1810643)) (node (lf 3260709) (lf 129755660517446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1044942872669356088) (lf 2617319431)) (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1130500273023090702) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1044909887320424456) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988683) (lf 954852741401444376) (lf 11610988683) (lf 11610988683)) (node (lf 130303739125925) (lf 98966515908636) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513037) (lf 11812429872) (lf 15906513037) (lf 15906513037)) (node (lf 7315726417) (lf 8560027918612425900046) (lf 7315726417) (lf 7315726417))) (node (node (lf 7674638247921714299016) (lf 864786796906020910) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 140754334040102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 14496858148) (lf 3260675) (lf 3260675))) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 123158187999296) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1044949473161969744) (lf 15101305045) (lf 15101305045)) (node (lf 3277107) (lf 2097368) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 1044953873959944260) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 6641611576436974796824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 1130538755930636302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1062968268442927112) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 900827138327379996) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 123155772080156) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 15570526312) (lf 14966907023) (lf 14966907023)) (node (lf 7852433461) (lf 17181081620) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1130537658700693552) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 135251071254566) (lf 3326217) (lf 3326217))) (node (node (lf 1261038683667218440) (lf 7822122127965194256400) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 532541) (lf 1130494775062216712) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1130534363923857512) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 8707610890496253411364) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 891802890870915108) (lf 155653)) (node (lf 84122707067016) (lf 6715326490739862650896) (lf 84122707067016) (lf 84122707067016)) (node (lf 499757) (lf 891797947497889800) (lf 499757) (lf 499757)) (node (lf 193520556818512) (lf 1130537662727225452) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 40133315338247) (lf 734170311808974864) (lf 8560226107782356140102) (lf 40133315338247)) (node (lf 10847144912193109418018) (lf 8264952076524132401176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 738675560972320788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 81373255860236) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 13087506460) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049777679) (lf 7822194193255813709854) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783577230) (lf 16846274670) (lf 130856783577230) (lf 130856783577230)) (node (lf 16443547861) (lf 1153018271562596372) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801187861) (lf 12080021539) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 100067235512366) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8191327264458147414166) (lf 108862053597240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 114361021104176) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3342667) (lf 8707908128071660404772) (lf 1335443)) (node (lf 10478164998020038606860) (lf 7822203192758487072784) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 6124994647185017716744) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 900809545336029200) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879620745) (lf 6346391615862070296604) (lf 11879620745) (lf 11879620745)) (node (lf 128106595147973) (lf 1130537656821645332) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908965) (lf 7231862344203410636812) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 10603487262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 7379517371482252951582) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 16577896681) (lf 7231862349700968775702) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136348821) (lf 954868679756505152) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 7379562419573154644020) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307448473) (lf 118760410406980) (lf 119311307448473) (lf 119311307448473)) (node (lf 3490077) (lf 2097208) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8560226095687728234544) (lf 11074084997)) (node (lf 999903581552459926) (lf 7822320286348798918672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 1130537656284774412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 135249057988616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 774708756306296856) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745452171) (lf 94568469331996) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 1130531059885998102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960495) (lf 129751902421006) (lf 7449960495) (lf 7449960495))) (node (node (lf 79724190736521) (lf 954857684640227372) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 6641611587432091074604) (lf 106114751783057) (lf 106114751783057)) (node (lf 117112149942421) (lf 118758397141030) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790460) (lf 972891878788300822) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615582834835) (lf 14228414548) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 7896161326730020814902) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 14497218640) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3211639) (lf 1071971067906097208) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 6715326495137909162008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565910645915652) (lf 891797947900542990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 9076680864566774104072) (lf 15906676933) (lf 15906676933))) (node (node (lf 10537279629) (lf 10201096216) (lf 10537279629) (lf 10537279629)) (node (lf 130304812884133) (lf 7822284264148849655836) (lf 130304812884133) (lf 130304812884133)) (node (lf 129757137731780) (lf 13153894427) (lf 129757137731780) (lf 129757137731780)) (node (lf 1657385143260282928) (lf 90169885884436) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675923) (lf 963865988708352046) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 12617996332616565440534) (lf 1130512369932877872) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3350935) (lf 135250937036836) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551489900690) (lf 6715299469142098378768) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 1130537660848177232) (lf 1810589) (lf 1810589)) (node (lf 3211577) (lf 135255768875116) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1071946878650089508) (lf 1106053)) (node (lf 118757524684936) (lf 86871082516496) (lf 118757524684936) (lf 118757524684936)) (node (lf 12953559197) (lf 138003205914632) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 140754334629998) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205143286557491204) (lf 878287698908119056) (lf 1153051260267364422) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 8264961083723387158552) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 137998641856532) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 96766418878476) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 810737553727979550) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 6641611579735509680158) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 16510050422) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 96767089967126) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 864791194952532022) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 14496784440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440913) (lf 134152230699056) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3539285) (lf 792724797640802342) (lf 872488965)) (node (lf 990895282651873428) (lf 7379508356586416799760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 85221546852364) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 972859992011096072) (lf 1925349) (lf 1925349))) (node (node (lf 13490069641) (lf 954870333050617872) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 7379409283991684235292) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614601) (lf 738675561106538518) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 6051198666989325418510) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 783720896249823267) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 7822284265248361283614) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 1062939682415673380) (lf 14295916691) (lf 14295916691)) (node (lf 16577798361) (lf 8707601875600417259542) (lf 16577798361) (lf 16577798361))) (node (node (lf 7822230218758660702340) (lf 12885426211) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 7822320306140008218676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564270233) (lf 1130533261996294212) (lf 14564270233) (lf 14564270233)) (node (lf 3440927) (lf 127556503011396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 8707908134668730171440) (lf 13221601413)) (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 140750441906352) (lf 1130485979371716622) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047258181) (lf 972874285662470152) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652990688889487364) (lf 810737553325326360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 7379481341585722294300) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 1130537656955863062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877742) (lf 17181032462) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 1008913530458210348) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460881) (lf 7895990184446622285868) (lf 12953460881) (lf 12953460881)) (node (lf 134704738771093) (lf 1130533259983028262) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248821441) (lf 1153052356557783062) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171548823) (lf 14362001443) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 123157516910646) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 1098987171132375110) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 135253889826896) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 7674737355146901635140) (lf 10134560903)) (node (lf 15369347237) (lf 6420241640352802766872) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 138003205963790) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 8560181037701221892104) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 878296495806578716) (lf 11610988677) (lf 11610988677)) (node (lf 8707655931444491223180) (lf 7822320292945868685340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129757137633420) (lf 13288824902) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679219) (lf 107762072190996) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 116559775957036) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 138003206242352) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 107763280150566) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 138004280311912) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 135256305746036) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 972885282657959972) (lf 1597573)) (node (lf 1286299) (lf 7084324422609508073488) (lf 1286299) (lf 1286299)) (node (lf 864795044384964764) (lf 1130534357481406472) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345441489) (lf 78074452492296) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9731907719) (lf 783715955024183312) (lf 8781695128555888640080) (lf 9731907719)) (node (lf 127005875364007) (lf 105563317338136) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 936833944576983060) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 114358605185036) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 864780749256523806) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 8264925058224903012382) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712329) (lf 2097403) (lf 1712329) (lf 1712329)) (node (lf 16577880279) (lf 114359276273686) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 954863182198366262) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764505) (lf 138004682096696) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 13288128568) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1107982273275691056) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 7084369458605781860368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 891797947766325260) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 9127264264) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 1008913528579162128) (lf 1006739467) (lf 1006739467)) (node (lf 127555161325704) (lf 86871887822876) (lf 127555161325704) (lf 127555161325704)) (node (lf 119311039013061) (lf 137998776074262) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 91268994875406) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 810742501865848876) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 7896107270340352737310) (lf 4362477613) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 1130500274633703462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248887001) (lf 7305658333195195957270) (lf 17248887001) (lf 17248887001))) (node (node (lf 30238650343447) (lf 954873077803057219) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 116560312827956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 1130537660042870852) (lf 778323) (lf 778323)) (node (lf 3178789) (lf 114362497499206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1153055656837546032) (lf 1105927)) (node (lf 1351843) (lf 6346382606463792283672) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 747682759824424974) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 882780298319167496) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940491) (lf 864780748853870616) (lf 9731940491) (lf 9731940491)) (node (lf 90671650296583557193433100) (lf 7379508363183486566428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027366541) (lf 16845668388) (lf 14027366541) (lf 14027366541)) (node (lf 7449944145) (lf 7231862345302922264590) (lf 7449944145) (lf 7449944145))) (node (node (lf 114910844559497) (lf 13087637548) (lf 114910844559497) (lf 114910844559497)) (node (lf 3557187603) (lf 98967589650476) (lf 3557187603) (lf 3557187603)) (node (lf 8117540287063797563540) (lf 1130537658029604902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 116561118134336) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 140754334302278) (lf 761941) (lf 761941)) (node (lf 3359023) (lf 15973679214) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 99517413499013) (lf 7822194189957278826520) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 1071941932995690510) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986815079) (lf 9076734907762302648328) (lf 7986815079) (lf 7986815079))) (node (node (lf 17043571204107) (lf 819740898585133084) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 16040845521) (lf 1769499) (lf 16040845521) (lf 16040845521)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 864790088998453300) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 6715425586424339398702) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1130533260654116912) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 129753513033766) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 6641530507245635469328) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 16845438984) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 138005219836022) (lf 1827031) (lf 1827031)) (node (lf 3408193) (lf 7305658340891777351716) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 8707755005684329529380) (lf 1597575)) (node (lf 1286173) (lf 6641611572038928285712) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 698136016963354636) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909264) (lf 7231790284410349322248) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13490004103) (lf 819744752043212816) (lf 8781713156148537688168) (lf 13490004103)) (node (lf 15637733541) (lf 116558433779736) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077023300) (lf 1044920335634071572) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908841) (lf 134149814779916) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 954849988058832926) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 7822230222052832739358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 90170355810340) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 135249997512726) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235077) (lf 12214362166) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 7379517383576880857140) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 891820488761327684) (lf 14564384921) (lf 14564384921)) (node (lf 3375389) (lf 15838576696) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 1153029268558086192) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 7379562399781945344016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187618913452080) (lf 1130531059214909452) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925315) (lf 14496628744) (lf 1925315) (lf 1925315))) (node (node (lf 765696608578928779) (lf 13087408144) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 90068884478223274941366282) (lf 7084324429206577840156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668971721) (lf 936833944711200790) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726061) (lf 108861181181966) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035244958226898321416) (lf 819749701120606252) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751783085) (lf 116558836432926) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 891803996086911014) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140753999036632) (lf 1153018271696814102) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 47830836371475) (lf 963886879429279828) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 8265006136212335362102) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 1130517868967493702) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 118760543928376) (lf 4764803079)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 85221681070094) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 7305793433487435923464) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 7896026204447548293148) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611397) (lf 16845766704) (lf 15906611397) (lf 15906611397)) (node (lf 7315726385) (lf 8781388847497343172622) (lf 7315726385) (lf 7315726385))) (node (node (lf 936845489248256140) (lf 900815587817930787) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 138000520904752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391))) (node (node (lf 118209782210711) (lf 5756068777307456864272) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 116561655005256) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1130531063778312272) (lf 1843421) (lf 1843421)) (node (lf 3391797) (lf 129757942218856) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 1062968272469459012) (lf 13356032135)) (node (lf 1368103) (lf 7084333434206809341976) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1130485979774369812) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 140751984984072) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750411) (lf 954852741669879836) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060967) (lf 6420241643651337650206) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 16846225512) (lf 16040648847) (lf 16040648847)) (node (lf 13724904574675183108148) (lf 7305649324896429572116) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 954862082686738484) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 7084369475098456277038) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1130538758212337712) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 17181229094) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 85771570872336) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 1130500272620437512) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130537662458789992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286727) (lf 3260741) (lf 118758262112292) (lf 286727)) (node (lf 972861642219094152) (lf 7084261372214724771856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499741) (lf 1130512367248523272) (lf 499741) (lf 499741)) (node (lf 193520556802128) (lf 1099009161364930670) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 40133852274697) (lf 684626312694005776) (lf 1153035867104346182) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 98966247473176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1130493676355878932) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 6051207673089068548108) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 774708756708950046) (lf 96216999387275) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 7895981169550786134046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783495310) (lf 16375832692) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443547829) (lf 972891878654083092) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 12080930868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319574692) (lf 7379562416274619760686) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571222) (lf 138001997414456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 14496956464) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3244369) (lf 9003074047650059616292) (lf 1597587)) (node (lf 103914386137229) (lf 7895990169053459496976) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 747682759690207244) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 7231799291609604079624) (lf 843843) (lf 843843))) (node (node (lf 13490004101) (lf 900827137522073616) (lf 13490004101) (lf 13490004101)) (node (lf 15637815461) (lf 6420178592157042720796) (lf 15637815461) (lf 15637815461)) (node (lf 110514274869385) (lf 1130538756333289492) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908937) (lf 7305649320498383061004) (lf 1908937) (lf 1908937))) (node (node (lf 1187857) (lf 10940039198) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 8264961087021922041886) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 118758262923300) (lf 5839167571) (lf 5839167571)) (node (lf 16577896665) (lf 7305649325995941199894) (lf 16577896665) (lf 16577896665))) (node (node (lf 6641530511650192507012) (lf 963875879145439267) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 7896071253637961613364) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 138003206406212) (lf 14564368537) (lf 14564368537)) (node (lf 3522845) (lf 108864805060676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 8707800048277673082928) (lf 13221568645)) (node (lf 999903581552459918) (lf 7896107262643771342864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 1130538755796418572) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 17180983304) (lf 1876069) (lf 1876069))) (node (node (lf 24740152582149) (lf 878296495538143256) (lf 24740152582149) (lf 24740152582149)) (node (lf 15772016811) (lf 6641611578635998052380) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 1130533258909286422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927727) (lf 130851414065166) (lf 7449927727) (lf 7449927727))) (node (node (lf 97316511015053) (lf 963864889196724268) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460909) (lf 6715398563727063498796) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 138003206160422) (lf 121510599237781) (lf 121510599237781)) (node (lf 208914994659388) (lf 8560226081394077073430) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 116560447045686) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (node (lf 3260711) (lf 127557308317776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 1062977062656868408) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295834821) (lf 936833944174329870) (lf 14295834821) (lf 14295834821)) (node (lf 15906676901) (lf 1153029265873731592) (lf 15906676901) (lf 15906676901))) (node (node (lf 11611021453) (lf 13087473688) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960239304844) (lf 13154607172) (lf 120960239304844) (lf 120960239304844)) (node (lf 1657385142991847472) (lf 91269397528596) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3422724115) (lf 1008901984982138926) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 7896107278036934131756) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 936845489918836784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3416479) (lf 17181212708) (lf 3416479) (lf 3416479))) (node (node (lf 7896026202252887867526) (lf 7084234350616960499728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1107999867945271376) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 17181802604) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1107975676205924388) (lf 1138821)) (node (lf 118757524668552) (lf 6420241635954756255760) (lf 118757524668552) (lf 118757524668552)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 1130538762775740532) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9740205143287027277830) (lf 711647910458277904) (lf 1044953874765250640) (lf 9740205143287027277830)) (node (lf 12282290311) (lf 100065759117336) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 882790749048438804) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 9395699724) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 810734798842003486) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221927) (lf 7084333437505344225310) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 16846340214) (lf 5436416017) (lf 5436416017)) (node (lf 1684411689229664342) (lf 10066788374) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 99516339626131) (lf 864791188510081078) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319459988) (lf 7896107279136445759534) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709622509781) (lf 16846094392) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457297) (lf 135251742343216) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 9076590809066900946982) (lf 1409359877)) (node (lf 990895282651873420) (lf 7822230214356251344912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 137998104985612) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 8559964864919107715080) (lf 1876163) (lf 1876163))) (node (node (lf 13490135177) (lf 963859940119330832) (lf 13490135177) (lf 13490135177)) (node (lf 127555161342116) (lf 7822131141761518780444) (lf 127555161342116) (lf 127555161342116)) (node (lf 128107668906183) (lf 747682760361295894) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 82472901722126) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 783720904101576748) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477615) (lf 7896071241543333707806) (lf 4362477615) (lf 4362477615)) (node (lf 16309215443) (lf 1071946881670430756) (lf 16309215443) (lf 16309215443)) (node (lf 17248985321) (lf 8781388851895389683734) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 7896107282434980642868) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8265118743802991411352) (lf 1071964473856475204) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3473695) (lf 130855037943876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 8781695110963702595632) (lf 11074183301)) (node (lf 319523) (lf 117657408552976) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 10403037198) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 8560081958509419560968) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652997286160605188) (lf 810731500307120152) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926672416805) (lf 7895990175650529263644) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486246156182241290) (lf 1130538756467507222) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7449976937) (lf 6125057700878335901710) (lf 7449976937) (lf 7449976937))) (node (node (lf 114910844559503) (lf 11543085091) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446912544912) (lf 8264925065921484406828) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1071947981182058534) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248813248) (lf 91270471270436) (lf 17248813248) (lf 17248813248))) (node (node (lf 118207768879239) (lf 14362632278) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 7822320312737077985344) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1130537660177088582) (lf 6510321749) (lf 6510321749)) (node (lf 3375405) (lf 17181573200) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 8560181070686570725444) (lf 11208302727)) (node (lf 12148056197) (lf 6641602569237720039448) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 1044920335231418382) (lf 14295801989) (lf 14295801989)) (node (lf 9003074085041038983332) (lf 1153030365385375752) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611119757) (lf 783715955829489692) (lf 11611119757) (lf 11611119757)) (node (lf 8707709976289488486540) (lf 7896107269240841109532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966988999) (lf 16845946950) (lf 14966988999) (lf 14966988999)) (node (lf 7986896947) (lf 108861583835156) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 8265105209906579554348) (lf 64324987412501) (lf 64324987412501)) (node (lf 122610110881991) (lf 1044931880975925296) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 83572547584016) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056347) (lf 1130484879457419272) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 138004548747372) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 17181868148) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8560172045895129923620) (lf 1138823)) (node (lf 1302683) (lf 7379472327789397770256) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 1130537656016338952) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 81372987424776) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110510650499207) (lf 878297594512916496) (lf 9076843033735778336848) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 7822320290746845429784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130517865612050452) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 14496661516) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 864777994370547742) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 1843409) (lf 747687708499165220) (lf 1843409) (lf 1843409)) (node (lf 16577880247) (lf 14496743446) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339658901) (lf 963870386754863158) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 8265105211006091182126) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 138005084799032) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 13959299128) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 140749299974192) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 7379517363785671557136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 936833944040112140) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 9663963152) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 882790749182656534) (lf 128107668906181) (lf 128107668906181)) (node (lf 893035) (lf 96766553096206) (lf 893035) (lf 893035))) (node (node (lf 44531361882121) (lf 810742495423397932) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 109961766567966) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 137999849816102) (lf 1744981) (lf 1744981)) (node (lf 140753999134952) (lf 792716001547780118) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 47830836387863) (lf 963880277192015939) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 117659824472116) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765570287955020955674) (lf 1130538759554515012) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195173) (lf 14497136710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1153056756349190192) (lf 1006706695)) (node (lf 1368227) (lf 6420169582758764707864) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1130494775464869902) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 936823494652919816) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 900803493190197272) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 7822230220953321111580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906611409) (lf 11141341222) (lf 15906611409) (lf 15906611409)) (node (lf 7449944113) (lf 7305649321597894688782) (lf 7449944113) (lf 7449944113))) (node (node (lf 792713258540826760) (lf 810743601377476654) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7717953587) (lf 7084369473998944649260) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406036) (lf 1130538757541249062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 108862657576996) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 8265105220901695832128) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 118761215713360) (lf 6241820701) (lf 6241820701)) (node (lf 3408175) (lf 16376332404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 9076734940747651481668) (lf 13355835527)) (node (lf 125906229502117) (lf 8264916047727113371672) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 1130534357884059662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1153035862943596552) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204103) (lf 864780749122306076) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189349415) (lf 8265105201110486532124) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966988943) (lf 1769627) (lf 14966988943) (lf 14966988943)) (node (lf 7852679221) (lf 134150351650836) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465171) (lf 900818892459933748) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 7379508373079091216430) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1071953478740197424) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 130853024677926) (lf 3260681) (lf 3260681))) (node (node (lf 1261021641035644936) (lf 7084252365015470014480) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 1130533264412213352) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 972868789983297572) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 9002902910864219226148) (lf 1204363)) (node (lf 33537050976269) (lf 6715398548333900709904) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309039) (lf 698139315498287116) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691536) (lf 7305577260705321746440) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 84122371432581) (lf 819734301515366416) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879637129) (lf 8265105198911463276568) (lf 11879637129) (lf 11879637129)) (node (lf 12101424440460528091144) (lf 1130533258775068692) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1621353597059760200) (lf 135249326424076) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 954870333990141982) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 7896017198347805163550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 137999715598372) (lf 15101206729) (lf 15101206729)) (node (lf 135805995245751) (lf 17181098006) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136316053) (lf 13087719478) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 7896026217641687826484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622493385) (lf 1130512371275055172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391773) (lf 15972810808) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 8707755012281399296048) (lf 4630814725)) (node (lf 105014031999119) (lf 7822284257551779889168) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744817) (lf 1062934733606715404) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 734172511369134104) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 118757658902550) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676909) (lf 114358739402766) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750796) (lf 864785697394393132) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524526737) (lf 8265105202209998159902) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308438262509879316) (lf 1130512369261789222) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753864818904) (lf 7674728322658879438870) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 47832447049751) (lf 963886874261880899) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405154423445291032) (lf 105565330604086) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 118760544624710) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3309941) (lf 118761215098936) (lf 1543626759)) (node (lf 29140078338053) (lf 8264843990133075312664) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 137998239203342) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 7674728314962298044424) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 1008913529116033048) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 8264961085922410414108) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832672909) (lf 458779) (lf 14832672909) (lf 14832672909)) (node (lf 7315529777) (lf 9002749776382260445198) (lf 7315529777) (lf 7315529777))) (node (node (lf 936845489248256136) (lf 900815593925050414) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308936883) (lf 7822284272944942678060) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 882802294390292528) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 129753378816036) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145159) (lf 5829855753602429288464) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 117661166649416) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1130533262801600592) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 135255500439656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 140751985475652) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 8264925054926368129048) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512007) (lf 9932333076) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 9076842994153359736840) (lf 7449927719) (lf 7449927719))) (node (node (lf 81604190059559036492267526) (lf 1008895937198424092) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 6641602572536254922782) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783577286) (lf 15838961772) (lf 130856783577286) (lf 130856783577286)) (node (lf 16443662549) (lf 972867689397911572) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 963869282075697204) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 7379517380278345973806) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 140754334122032) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 11811618864) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 6346391609265000529936) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074909) (lf 137997836550152) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 1130538761970434152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3293509) (lf 1044925280483213348) (lf 548871)) (node (lf 118757524684948) (lf 7379409277394614468624) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953559221) (lf 936833943771676680) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179345) (lf 1130537662861443182) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9739988966106397196292) (lf 878285499884830736) (lf 1044953874094161990) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 7084369463003828371480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 1130494775867523092) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 774706001822973982) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169894) (lf 8264916051025648255006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 16846323828) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 90170020102166) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574676) (lf 7822284274044454305838) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076770979996205891734) (lf 114359611818040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375377) (lf 129754184122416) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 9076861023945032040484) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 95667175669776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 1130494775330652172) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 7305586267904576503816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268844169) (lf 954852740864573456) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 6641539521041959993372) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013063) (lf 140747891441684) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976939) (lf 972867688861040652) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 10603749406) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 100066161770526) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 138003206144036) (lf 14430150867) (lf 14430150867)) (node (lf 17249001705) (lf 972867689532129302) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822122132367603810436) (lf 963875884313002048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 8265006135112823734324) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 1044942876092203076) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 114362363281476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 8781587024572645507120) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 109960827043856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151792) (lf 140747891376140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315726437) (lf 7305658325498614562824) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 783715955561054232) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 6715398554930970476572) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1071941933532561430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 134149948997646) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 1008900880973791267) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686289) (lf 7084333445201925619756) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771141) (lf 1044926383417786406) (lf 134704738771141) (lf 134704738771141)) (node (lf 208914457788476) (lf 1153035863883120662) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 8265105215404137693238) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1071965573368102982) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 129756331606096) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 1071984262045827128) (lf 4765048839)) (node (lf 12148121765) (lf 8264852997332330070040) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 1130517865209397262) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 7674737322161552801800) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 711654507528044572) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 8265006121918684200988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332327052) (lf 16845930564) (lf 129756332327052) (lf 129756332327052)) (node (lf 1657384043480219696) (lf 96766955749396) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3422740499) (lf 11677319203) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579237) (lf 109962706092076) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 1130517867491098672) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 96768163708966) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900678) (lf 7379382255796850196496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 698134917183275016) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130538760359821392) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 135255903092846) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 140748494667812) (lf 1204357)) (node (lf 237595) (lf 6641602564839673528336) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 1130533257969762312) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 140754334695542) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9740205143287027277828) (lf 774708755769425936) (lf 140751985573968) (lf 9740205143287027277828)) (node (lf 15503646887) (lf 7822284261949826400280) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 1130511268542185492) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 819744752982736926) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 7822203200455068467230) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510223377) (lf 2097179) (lf 6510223377) (lf 6510223377)) (node (lf 1684411689229664310) (lf 107762206408726) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 117108525670547) (lf 900827140072210486) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 138004279394360) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522833) (lf 17181311024) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 1153018272770555942) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 8264952072126085890064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 882790748511567884) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 90169080578056) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 963877532305375248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554490237064) (lf 7895918118056491204636) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502125705) (lf 1130494776001740822) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 6051207674188580175886) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 878297596391964716) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719377) (lf 105563719991326) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 1130537657895387172) (lf 14430134419) (lf 14430134419)) (node (lf 17248985305) (lf 9076536757075279380502) (lf 17248985305) (lf 17248985305))) (node (node (lf 7822230220957885309060) (lf 12885450816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 109963242962996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778333) (lf 1130534361507938372) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 135253084520516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 8781713125362212110384) (lf 13221666949)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 565315) (lf 16845488142) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8781442887394336833544) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321394720907) (lf 878300893584719896) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416781) (lf 8264925057125391384604) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832771269) (lf 140754333909014) (lf 14832771269) (lf 14832771269)) (node (lf 7449976913) (lf 6493992582353198022670) (lf 7449976913) (lf 7449976913))) (node (node (lf 97316510998665) (lf 11544059948) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1130534359494672422) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 109964048269376) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794717) (lf 1130538759688732742) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 15571026024) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1153030369411907652) (lf 13355786375)) (node (lf 15369412773) (lf 7084324427007554584600) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 1130531059349127182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 972891877848776712) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 810737553593761820) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 109961632350236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730823) (lf 13959913552) (lf 16040730823) (lf 16040730823)) (node (lf 16577880275) (lf 114359142055956) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1130531061630828592) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301653) (lf 5829873768000938803216) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 1130485978969063432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 130856380489838) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 17181884534) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 972886382169604132) (lf 1204359)) (node (lf 1269907) (lf 7822194185559232315408) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 1130538755527983112) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 6051198663690790535176) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10268778631) (lf 810737552788455440) (lf 8781713142954398154832) (lf 10268778631)) (node (lf 11879637157) (lf 109961363914776) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 118757658886164) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 900806791725080606) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 7084360459103108497438) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 1130494776941264932) (lf 1712273) (lf 1712273)) (node (lf 16577781975) (lf 127553416003606) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 963877534855512118) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 117659421818926) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 138005219033144) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 1769528) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 972885283463266352) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 8264961079325340647440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702576) (lf 118757658820620) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 108860778528776) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 10939924496) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 6641602571436743295004) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 1130511268676403222) (lf 119310502109321) (lf 119310502109321)) (node (lf 893029) (lf 9529917454) (lf 893029) (lf 893029))) (node (node (lf 44533509398541) (lf 878300894926897196) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 7896161313535881281566) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 882796796832153638) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999134936) (lf 972874286601994262) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 47832447000599) (lf 13423108168) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 123157382692916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 140754334285892) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 936856480001851448) (lf 1543577607)) (node (lf 1400995) (lf 6641530511643681980440) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 792718756098211854) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 118756383064072) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246859) (lf 900827138058944536) (lf 10537246859) (lf 10537246859)) (node (lf 90673421238059478307651596) (lf 8264952078723155656732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832771213) (lf 16845684774) (lf 14832771213) (lf 14832771213)) (node (lf 7449747505) (lf 972867688995258382) (lf 7449747505) (lf 7449747505))) (node (node (lf 936828446616682632) (lf 819750800632234030) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 7896026213243641315372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 140748629696550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 114360215797796) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488007) (lf 15033172035) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 117660629778496) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 138003206504528) (lf 761885) (lf 761885)) (node (lf 3457327) (lf 16510550134) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 1153035866970128452) (lf 11208417415)) (node (lf 125906229436549) (lf 94568200896536) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 1098963530759962638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1044953869933412360) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226311) (lf 900805692213452828) (lf 25839664226311) (lf 25839664226311)) (node (lf 34637904994343) (lf 117658213859356) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040730767) (lf 2056408) (lf 16040730767) (lf 16040730767)) (node (lf 7852564533) (lf 135249863294996) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944596496389) (lf 900827139937992756) (lf 15944596496389) (lf 15944596496389)) (node (lf 93089501971846011145191444) (lf 8264952088618760306734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 1130534360165761072) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293449) (lf 134151559610406) (lf 3293449) (lf 3293449))) (node (node (lf 1261038683667218452) (lf 7379400270195359711248) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575901) (lf 1130493675550572552) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 1071984265065775208) (lf 1826975) (lf 1826975)) (node (lf 3473729) (lf 8560036937906308562980) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 1044953871812460580) (lf 1335435)) (node (lf 51129237020685) (lf 7084333429808762830864) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 1130484879725854732) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 8559955857719852957704) (lf 843877) (lf 843877))) (node (node (lf 9731907717) (lf 864780748316999696) (lf 9731907717) (lf 9731907717)) (node (lf 15637815463) (lf 117657945423896) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614661) (lf 1071941933398343700) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 17181016076) (lf 1908967) (lf 1908967))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 8264952079822667284510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 882795697320525860) (lf 14027399313) (lf 14027399313)) (node (lf 1112522164304265398) (lf 6125057705276382412822) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626117) (lf 900827140743299136) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 8264961099116549947444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 936856485035114564) (lf 15101272277) (lf 15101272277)) (node (lf 3440925) (lf 16375513144) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 1153030368069730352) (lf 9463472261)) (node (lf 855771350710796430) (lf 8265006115321614434320) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728433) (lf 1130533258238197772) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559947) (lf 702645109250031640) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 138003206029334) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 14496677902) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389090457605750792) (lf 900827139401121836) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460911) (lf 117658348077086) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530437) (lf 936839992360697894) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 8560172038198548529174) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 1008922875703066708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937331224) (lf 7896107283534492270646) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827027) (lf 138003206422598) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3342709) (lf 1044949469739221048) (lf 2617368583)) (node (lf 55528894341157) (lf 85772107743256) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 882790748645785614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 972885280778911752) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731940485) (lf 10200834072) (lf 9731940485) (lf 9731940485)) (node (lf 130304812916909) (lf 100066027552796) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906414733) (lf 1269816) (lf 15906414733) (lf 15906414733)) (node (lf 7047094321) (lf 9076536752677232869390) (lf 7047094321) (lf 7047094321))) (node (node (lf 936845489248239752) (lf 900815587818102830) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1130511270421233712) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 130852890460196) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 6420151563962208682000) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 1810645) (lf 1071971070926241872) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 17181769832) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3383707) (lf 9076843027138708570180) (lf 1122313)) (node (lf 56628540203047) (lf 95667712540696) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 10403086356) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1153051256106614792) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961376916589078724614) (lf 10940022812) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 25841409253391) (lf 6715389548831227346974) (lf 25841409253391) (lf 25841409253391)) (node (lf 122059750949006) (lf 16846258284) (lf 122059750949006) (lf 122059750949006)) (node (lf 16443662517) (lf 1153011674492731412) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465157) (lf 1008905283517022260) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460773) (lf 7822239238048180518958) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 107762541953080) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 107763951239216) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 6420178585559972954128) (lf 119307280507017) (lf 119307280507017)) (node (lf 499765) (lf 882790748243132424) (lf 499765) (lf 499765)) (node (lf 193520556818524) (lf 140754334580840) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178821) (lf 1153018272636338212) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p31817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465e2f88614a32b14a4378519384ae0afc013517180b645c28c8c395050d463e3b787518ea2202c23a518d8032190a8c5c68308eb114423a430f861e1b2a8c4c45100ce11da42dc85310b5461e1ac83eea30b09543488642a3070a1c8c0d0bd0edd45fe0b6856b0a6545f62f784fea2f701a488d51798a7e458a8bbc0890f6b1ed48bac86f0ee145ce85e884aa2e3114423a808922df202c436876ea2db12642468c04a2d70af418c51699b2a0dbc65151678a72459643b882990d620a28b1c457096e4586022846ea2bf190c39f86ef0b9121ce43f87e68ecb21cc3b2915d907617fa8adc3f90e85117e227845ea2b321b440551578b7a13928aac24b04c5454e03580aea2a301a403784fea29f0ffc3a15143889e192c249845ea2831dfc3db51338bde1852898c36f0c9a00e413247e1877a1efc43687e0a2370af405c81229d033a0409b81291d793a0674081311d2544560b481a6a18710ac86147998f3217fa888c5df08ca13927ddc211083e06cc11b4f6f8832450a760c3f90b9e179c3f2c6010f3310dc3aac84110861fe22b2c2150485112e2b281af8ece1eaa0d4c1a9001e06ba224c44b07a211223a9c0090eaa1d4a3adc33b21e50efe41e808190d61e62002c05700b2016c02a8125010602040998fbb0fca3aec7888f811eda0c2c1df866f00090a7e3268262800b0a7c7db800500020a5c7aa875b1f250efe029829f1f6e09540028001052a3e4c14b83a71eaa3efc3268673077d1f9609a805700aa1f9478984f11d59213e22c91328fcb04d402d80550fca213c75e911b1f91213e3f2805509e213bc76247e59f7604cc09a80810106049402c8055000a00047608f831d7a3dbc185829f1f8a0a5c3388f951eae1d6e32683bf8d3a213442787550eb61ed43f28263077e0b1c217834c9d83016402a91152222450414f84f11d8144467dd80810106016402a914f228219c434d845900a61a5c88983a709e2313c6268eb71d92444424184ed0aba15cc2bc91310b91453e88a8fbb0102020c02c805522820c2c6268c4f0d2e19c434d845900a63adc888848309da15742b9857f0af217247649131a2620efc217873b0c221d32888c49f22223ae28a6c3ad0b0a0d6429381aca29715c424151318fc21f943a8875b10c2213c38886210d39001e0038001226145262ef84e8a28f0d641d55145809e06aa8a1c3f9086d1f8e89a87e2a25b21b4425512b90a61f927ddc13300ae016402a8053071e3eec8968ead1e123c2c18591129f770e3c09981350106016402d805500a600140008fb31d763e047b6830b04aa0a5433786910d160a5c7dd8fb71eaa1934888869d225621343aa87b504c60b442688fb8a25b04d402c8055225a3dbc8a0c4f11d6544b61c78133026a01540299113225a3e0c1858ebca25b014c1c791130d2e1164099805900aa4504896849f090617cc2bc84f1189e313426785c8a2830e3c02991130106015488a830d06160a7c76291111d814456099813500b6015488a513f88ae094c0288026a27b149c2e4513b8bbe172242ed1370d391d7e3af885ca27331d463985c8a26f213489ac86f0f6944ce2b984a709051ef60b4804d070206aa3b1c7630f7902ee10c80baa263192c34e90ff08c144be2ed851509c9448e13480268f6313c4277831e8edb1ec4300876d10891e9e89187a6a25b3ae47bf830b1ed544ae7d291131ed544a612a8294a24f05a40ef5125882208aa891c87f107144860d0818f004d447e0c5819b004d08ae2f0822aa23b177c2a9511b89ee13ec7d951199062180288bc409068a110288acf831d6a13c47c042458bee08540908244a213084c884511384aa1a5c14a480390061dfe432877ea22319c488046058b561812883c213220d20160c288050f23214c3c8510f90de2002886c839105b21fc416510b8f3a20ea3e7c8750f9d20c685a883a8ecf1d9c41851098bc6441e205822ca20b201c41b87baa207102487650a58bc64292880c0070002192c22f869d21ff2004437884ca1fb0cdc1968a20a1f71aac35f50f9867e110287bc7dd10d621da87ac2bd0635215e3b5887a90ab02f435990ec8dcf21cc35c876510aa1b9a3b4c76910ad436620090d8a1e7102422050f181d208b2877c25704b20fba876c2bd05d943ae8668434a1d31fcc3cec8750f3910ce8668432a1cf099c20682e6a1cb046c12250e382da090a3edc8750fb5229622d85c8914722944518026a1c314942b2427381d609cc17750df866e10da86ec1710de6155286dc6b905ad43662eb86b90e8d435e1ac90d5857a10341f750d3841e175c11050d182e207da867c333066e2852866d0b50fe5432e20781950875432613382eea18f08b4114840f035543162eb8744a18708540e48242a183199c23750bf8f6642f643687be8ff71db43fd47d790b21f5a3e9c87f0fa542ee0b48026a173085412250b78a4e155285ac87510e542ce1088337083610dc11c90b18fe242be43f87a68f5f210c3d750ad817a0bb2855c44107a60eaa854c4070881429e20682e8a14b084c076841104591e8e20c83f7041e0c9421b80c70ff2088c3b5c76b0f45428e10780c7044604f43ce88750f1108ae1098197045510ee109822a887310ec1e18438a143083c2e883f70441427e10885e9083608da302c0ad0419180e30285af0c0542761dc84170871) (ReplayFast.packedGroup 6 0x17dc85c50db8e5a1122863c6970905428e344848290ff17442ff487580e24782437c05923a921b624891e290d7084c86348678802428a432c677247919ee33d91f890b3016490e485380ce473a424c40321b5210e02a922890830e5490a483780b2488241ac05923f520ce03391ee904b11448f2482380ce486a14fc24b053d08861078220846708441194239842208e2410c5e321e10986125826084cb092c1324223841e088a231c44f08c508ee108823a846f084411b4235842208d2140c24d050111de2288476850b09341424283849a0a0a3fec42d21c911e622884788f4b1ff43d2478f8ffa1e3a3f7c84310811d863f787608ef31fbc3bc47cb906e1f2a3aec8370eb9204e41b88129033216440c478d90b21e3240bc86b102d1f7643587dc8fd721d43f5475990ea1d622dac87f0b691f7e43f87de86af214c1ab481f90a6219a3f4c8650fd1207643288248efb21bc3be47d990da1f623a7c86d0e9d189e42486268b6b20cc2da47eb906a16d2266c82309991fa640f84cc8fb3207426647cb904213321e7c7eb079d1d663f483ce86af1f641ab42bb8f960aea004c75900111d5e3ab80088e9f1d3c004475d8eba00223b0c761001146461099190a40f0184903524f8bba465a8eec07923b947f603391fc876311641d8429584aa0a528ddc2532375465639f919484c7194c131517f88b645fa8c5c06723151d6e212875a909f01e4427416f842e05ba378c73f0de1089e10982268453084c114422f842608ba13cc25304f11ac63a086b089071164241453388b614ca120c2150481091e10a8246847f085411f50c5880a4312912c6932449444e03d9112a49b0f8c1ee83aaa497070401342f18d361ce2143c677049a48ec14342eb85d60f54178524982e2081a923c0b302014916339923b23cd490e25784590ae20ec2896c5b709fd1efe33a87bf225a46fa86bc42921ad202e1b281aa8f931fbc3e447bf849a11443df880b050e11dc1c7855d03c94906071923f8bc613a23cbc6e90abe0e6c3cb43c1885e0f02423c67523491e5e0df8711108e1e5a91ec08d247745cc34e52398c9619d48d351c38bc6470a91bc83b104f21d4413523584aa0aba2a6d0e90861150e2a6854288c3113c2305233849a0a1a905c24d0cee482a8fcc24d240e0c0c8fc52318cea463a917c1270111467e03b8255074e467a916c67508e948ae08c8026a2c309348b052298cee47ea2bdd181010d15de2bd8576a3b701e48ed45418a821722913c4f90b91489622c80790afe120a8e8c06323a1488e2ef8554a42b016490a522183e60dcc90e521f8caa14dc37d521d872a1f84046478190da1e028e7c39b0abe473c8fe44b58cba12d242fc7c90df61fbc42f44b58a9212d23f3c87f0fce0f3a8fdc24d23f5486e1c991fca433080402080aea42f1a9405751f580ce47d48fe52158d0202343748711108e1f222adc71b075d155e2ab85b90ab5484e1b989e0a423019c04691f5a3ea1f22907c40905cd11be22b846ea41b04043c2880ea32317841144801900221bc03391908f2721b43c9520b87260a1a8fbd1f701150236126808c8487090c82351db8d12116425691daa41318d431b8026a3df11441cd91e523fa47bc40945778aee17228a5c4590d0e12b48a552078cf611d2434c61f22e1211e3f78868900f21bc42386268ebf1d7c403486190da21828c8c80d2315023e1268059011b1a048c84001811a00040475205889e00c423044b588ae12d2901c68322e148063ce87a8a3ff0b141f75175a2ea200225ac04f096947f61268683050d12d625a846ea30709340f88393230602328fdc2f9050947e640991ef050947de3bc91f58fde20548c551f390a21a728e9c39306e61f848e951f1a21e20328f7c8370f8d1d463a887fe8c7318e4365456f8c8e1a722b5c56f0ad617228f6d1591095458617d82848b13116425291608b0f161c2df8588a3d7164c8f4c5270b09199e333854722c5430622b90c08007015c0df80030115479e1cd91d2a3cb19fc2af8476a3c746fc02d885101161dde41b877687631a4c0378482875f0ebc1ed83b0a263092c89851d3849a474a8f0c1e503c6003c08880aea3bf1f0c3c2c8650f09477631f863323b715cc24151d9801e002c0ef51d7801607828eac24d050a460404551d38cee018c14351d1849a058c0f78393050e473e0df87c50f2b214c3ca438d8a3644ca1c4c38d07a60e22431c5f308f616022cec51d0b391c36313870d108e21bc43151cd87f2100c5a841e79f2e07cc77841e383ce005c0f151cb9fda3d941ba8ef8a393106c2f48798a38f3bc47cb81ef1e2947160b481a48b3b17642ce8614a387007406b90c6a38321e43e8c8590fa146fe33a869ca37b0adc18451bb8cd609e22a1c5430b9146e634891b78d561b2a8dac0b701dd46ce08b8026852b10ac2168294a36310a41d451af8c82009a8d6c16903c1418e314862b0d95418682f90630d9a41828d5c66321f546a633b8067234f1a748d2c7511095098e125803505a2098a8d1c1690355411e05b8122a08b17cc2e45043a08a411c366904290e70f3c4398870a1c7085487185c8a337063c8cd51a184aa467e34a8294a33b16dc27e461d868a1122121c5f70485186e30e85b70c351fb61e787fd0fd9466e2f0843a848b10b4122422d842608b28ccc4250d95)) (q (ReplayFast.packedGroup 6 0x19243258edd1da6199c76b4e8582c21f247a68e851d4240043258677090a1a7442591592316400c25790049d430174242920b07261f1c409918b1d4212bc5df90109d432efc8094e85890a129425b900500ba482c3e388132316405a0b0c1611d61349e4258751a2b2462a0b0c7c9090a3d5c0b08f291e3e19dc3a88f25231645644258d271d0a203c7914e85890a15bc26f8f2a9a4f121474284b71e4d1d462578f2682c31f2405684850ea205847508d271fe63fc403092389a4f475402f8ea31a4e48ca751c7c7217a204c425918b2022203e325869c82c31d440b087c9015a12144078ea1a0323fdc8fa8d27871e4952407cf57101e137c36c9008901f12144078ff300c219d423a9159109615bc26f8ff8901f475424284df101e0e54693884b0d3a15bc3249027204a1c848144d279eae45648c586d92035203e02f82872466191c3e3901b1026462a3a8c1610f92026c0568485095e12947ab87511eb51e162ed84e28ea33d3402f9013177e0e3c0f281e302da17dc6938d250b92138479741618f92026c05684851eae3b544078ea71d4205847f987511fe10586126878502c2113c8084ea19d4a3a84751918b0c96456442591be82c302cc02f91d50f0a404401b81609d4f121405684b7202e3fd43c28ea6901f40647fb8ea90f0b017c059812b231647d4407838f0f0a078c11880fe9dab1f242578f58977f192c1434161977e1ffc85e874f246605841c781e48f931f2415092530f913b3e0c8816e9d5f192434e4bbf806e450a429c65508c11f263e48853239e4852591cb23166606cc5df4b23836e06d45914eab8dbe3d5a3e4c7c91db247944298f571d5e3b347679278913b152423747c9a4d2214c8f28f570f9249d47aa47c99e4a3ca478f8f2100c219ec8c591f50d063cb440a92670d1a1f2414282f30db246dc79548539eae22744298ecd00da431c150925690a7479444e8eaf1eae3d6476d91cf24c612d475581631daa3b440f788531dbd3b6e92b8ed91d9f01bc92d8eda913b3b3c1508ecf00da431c44e8f57202a0114057829d1eae431c7fd815a9dc749ac0804ecf9eae4794767901d055222747ac8f071dc6056c9388f4f09be1b747ae4f0782623d3a771cf0724e2199c25a83891ea23b8c8108f60a3ab19dc3419018a04307bc909501d9eae3b3c8f7500b85f24752767cf5723ca3d6403790a324da01bc851925b09063b3c314866722c61524805902103de3b8a767cf290da63cb244ed277203a479444e8f5724fa0a8476c829d0dbe3b3a93eceaf1d9a49e676a91e31da13b7e3958edea4ef3d6480e889d23ca49e493b527b8e66112293cc20103d60a847aa80611e0e3b8c7a88f4d02c60e4c8c588110f2a06fc2af872b1ec549de93b92539eae0a7492952779eaa3c1c93acf5123c63d32939c40b087549be213823ea4c310ac11f51e3872647d276dc6d31db54076037925b2146478a44ecf57113a49bc9388f56913b22741008f58913b4074930889d007e19742d2846ea03b40748f78f56a4c34794103501d913a00fc03784830c524072810cf511eb63d3477191d31ec13cbe36c9020946b178c114489d9eae227493091e524e628d489684e4946b01bc1d890a3218e0ebc7978eaf1da228d47664f2f875e3cbc7a88a351e9949ce93792719eaa121c7a9526f80de428c936cf5309263d6a935c7850ead3a167428f291e4a3c8c3a8c67500c200dc3a89142a4d301bc92d91e2946b0e4c0538a349e5f3ca47908f231e5e3c7c325805f10c9478e8f18f56913b22747ac82010cce3d5c93080a7071228ac7a88ee306e63d8292cc5f1048147e633184e8a183153c86051cf80de428a44ec89d008a197480ec46f0b4a3d6244ecf57113a01bc8f74efd9a42348c2e4489d9eae227423891ee9df717dc120489d9eae47e402291e51eae0a7477d84830c5211bc44e85a51dad3bee0f58f25239e406492c8ff30402199c77d91d3203922767ab9261008a479424183b124b619bc31b862908de0a74053804508ae227401380bb058649aa44ec29d014e05840c585a5075e3fd477e8ea7016600cc02f9269113a4036790839b201949ae1d78f511e9a499c50e83031ebd49a602f889d24cf0e4c1ca8f2e913b093444e923324cb1d743e352639daa121c76952619d6204ac74351e580d6479400780a121c9405680a90190926404292fd0af046d48a602f9228a4bb19dc142525b8d1e120a92cd007091a400a92bced9091a3b5292ac1e30bee13fa928c5f70a05402e803848d2006120c34786d32015485615482a124a1405624684872029479603591e5242a0aa415090a324a33ac47aa8f4d1e9e408e03090229ffb3ff48c55215a3ca01ac7ab8f5903fe02bc90a925124a73d6c36f8f4ea4a301ac14e814f1d6243947aa8f4d1d0e01840b0816908a209348c580b31dc620340198752a42b01ac241868f23c7478c7ad51e5a3ca48547ac523d8d461cac39886f10c8548862df84fea43710a41d552158e663d928f2cf5700d647948fcc2ad218e47be7ad848d1ea9479603582a91eb612347aa84830d1e478e3698f5e819f033c01351e18be242e28efc5dd0451475608091df0509473e80b848d203d408e8c5868305f23ff640a87c905093fee7fd848d090e3ff480a84df0dba408a7fdcffb0dbe4062878c791001143960f081e50856) (ReplayFast.packedGroup 6 0x495417e82f91a9949562e185bd0b8e314c17d91389aeb086410a92549ae331c41eb83e905da085c1ef85bd043208546b88c291aea346416884e909d6115c0138255063634c4497830318ae495628b812298e30f5c1f482ed042e16f410c8c711ae230a49a78d1905a213a42758457004e0954698925504c635843d9868300ce42f41428215120a13dc28b8c5701f2223a9a7c2170b7a08649a64c71842e16f410c8c71269b44fc2754c7187be0f5c1f482ed269e4d5418c8c71042e16f410c8c2326b24d32611cc251836308c17c82cd125d4d661ef83d707d20bb49a79355063231c49ab82cf125e0cbc28b888ea6af16f427453558b7a13dc2745353a30202229a5c41b086931c61eb83e905da085c10c934b004e30f41298d2b059616f4274851709ee223c0948c70a4ab16f492a534b8b7a4d2a9a8c14b02454d3e10b85bd043209549a6c0272697115c27553498cea45c29a3cc410daa30a2497c217043224bc4968026a68b116c22c8582a68717d438d81db0b094d063a085c8a67f095c12a8318a67b174487b533b83a60764013533987024c2a99bc2c3063d4cd622b84e2a66710ac2fa81db0ac94cc62f38bd6a65f1744841532d8856072411f42418bea072c120532b8bea072c2b253298856075c11f53278ba2420c992d10b0bfd4c8e2e8908322161802990c78f10894c7e074822ea63b08e498dc7a70bfd4c662f98504a10710040638222a0e717a45974e71a0e639c42459082a62f0a341d751658ba61be43a49165261d4c561a0815ca627120401353118bda165430a530f8a4a14f2956c3d507a20a2c956530d8a2e1392985c66904f10c8614582aa863b0c841ee831ca61317cc0e2859b0b094c1e0cb9190a5d7103c9755305814e0aca981c6b90e854c0614483aea5ff073410552fd8bba432a97dc0e304514be61a08147063d4bde212831aa5eb1f4c18250f9884a43e2979c48109fd4bc62038444a5ab4b5443b52ef86a20e72976c42506861102975c195044d4a860b892a0a5bb109496e46398c6618e2974c2b724ad1bbe3778532a5cf1f9c3e682d4a5cb102c94952e385120c6a970c113063d4b7e0719108888f0cfc22352dd868642a296dc2b706520b5a96cc35125af1be41bc52d5905214f2969c75d0c4d4b462118440a59f1764966c59f07194b2e0898318a5930ffc37c8744a58f099c1ad838281bb146c30c40d181ba0342962c267070503460688026a587041c05d52c1868e099c15552bf814e083295ec359070d4aee27292b98cc611ba95bc1ad04194ad68668746a56703940af52b18bb20e321bcc3ff06f21d12799c4111e654abe295816ea55b042c18c482b8f4a20aa799c5dd1e654aae04b820aa55310142eb92a78d661d1a952c26707094a8e2938582a5431bcc1c3529f833a0e1a94ec073004d4a6e04b82b2a5331d2c22452978be2430a94ac6b921b2470416a52938846111287bc17904410de687b8378a5230f8c174528f88820f74174528d834610ea945c5ed0b2a185a944c59f0bb2185a943c34b08914a16087831e9e6703841164e4785120c62713c5dd0459388e7998e2700ce01947114e279e66391c0318e269e67015c02c805b1e654a0e32c9010a50307ec8d651cf8962473a3f1d02106e21f8a93fc055025a021a93ec1f320161ed400050bb80e242ea93cc683050949de808813322ed49d630f82849dbb01cc76e5271882206b2002c08b000a0002429c53710a549b6018886ca4d719dc34e526981660a04931c0fd03721d4a92bc7e70f9a0b5a92ac4ef09d1494e3f388710e85491624b880ea2c319ac8b0522f8cae0dd404387b504c9118632c8460a42b17d485c5213809205621dec77522560ef244ec4a111394836324920b805a07cc43651f38c9a40428f8c423215147be0159170a3cb00c404551d58056015491751a78ae61284863516180a211ba87fd0ff08bd15b62b685670b913c9e7938264a1831ddc8f9502983da022a27ac4f50b91409e02790c0a04b195c808481d8cfa45823b9c81d0ee540861b8865704c9407e32c845ea03b0d641d6501b84ca1f8e3f183bc9e4f3c9c0c250198cfa0a1280bc74f0ef6032a80ac1ff22a5404e23a91f108bd401e02f9006a02300d41659154a01700ec1b78264a013018c1c99232a00f02cc094900aa007019c33b864b0912469a7f9c03d09123fcc1324f2b9e562132800c35908520eb27fdc5b70b093fe607284e69fef07140b74ff5884a42a27f9d135109a46fa7f8c52720893d6e404876304c9291652289e7036a281a797c40908820f74176485da262193442e4f2d8be6140a795d13504c93ca62fb85649e4f1e443dc4f2587262efa791c1951e43103c783c5e30875202e33b880e88c300f423082650a6a202a76fc68300ce0bec7fe4edd862e1a44894454588560eb22a0c5450a813b6e21184429db317fc3f5883a9daf018490382fd24193b560b491449da70d641c142c5858a190a768c5bf0a053a961008ea49d9b170c27f416182c23b341508f5a9d9b3d5c36f8161053a3d3a401c7070aa1194632880b3006e0b3c065880308bd3aa62a881aa9d4f178c9394ea58a6a069a751c79d21413a861ea822c9d0b018c90547c98c9649120b0c7c90d4a1f2424281611d0a3fdc80391e3203212bc80f4e8582c21f242428e851d9a3b440318393050e))) (q (q (ReplayFast.packedGroup 6 0x308401580b305f23342610d1d518414d9e355868f0d954d5688c8746a69f34fc17c8c64a2ef144c27f4e059c0a34c223ec47d09851d7e3af921ea2a3073c103430b861614120a4c14302920292878c5a70c293c9e0348ecc9bbf170c8a880a49b0718c435f4d2b8a9e4d3a66fc65706ea3c9a668c0fd0edd329e17c81f1072649fc8c08280987b1ed48984be7891611d2400c801203d2e1610b821904aa01ec013499f8cb200f48bb915492ef07c40004625842e08649b340fd849a1e0485e8285050203f431281b90e9d235e2478ca69147175c2028746914342c421a4887836a32f2328d0f1030903260528cd9184204a40998c4d00d22fc2052c0a50ca24d5445184bf19b230845f3812909ee3132052c651114602ac0528cd907d2085c1eb82190192009c12982e726d2223a064d3550ca2228c25580c909a202b405584bf090a33644438c2119ca33e4675864b1a560f5c1ef829919aa110466f806711420ee414348a3819219449aa84d107d20f5c1ef8b8505ce09ac13482670d76094c1538c9b1bbe190c22c8c3d08824de410b8219114625dc4cf8cdf014e0eec46b4c3d819219449aa84d107ae0fa45c282e704d2326c13582531bbe1aec3218459054e33641ef844126f20cdc4cf4b85819219449aa84d119b2085c1ef8219187a094c332804305320a9c13c802708b22e148549379133e0cc449f4b8588b2134410b8219170a4de44514b8587d20f7c0a58c4d063242a49bc8cd505f22e1261ec0c926aa13446728cd90ca24d5406484d1184234ac1f483df006e334416592830f6e1dfc4978c3c9a573344672803d1b0530f66268d2b09ee13c418d82a118792f9e5f38cf89bd3368c6f484891b794de661e8ce4a6ef12342498d9aa6eb009c22c84fea673073c99c516582fa45929b4d36918414dce6a386d51a994dc663682f91a8d4db668a82f918a14d561f483d726aa0b9c064936d26df18bc31e86bea6db19442de84e526d7085c10c8457008a009a9b4c2cb19a14d9e1298043004d4d961f483df0432085409184fb06354d862388bf4a6bb480c69b535b822605629abc65b21f521a60448771221e21a422f5355842e16f410c935aa69b368c24a8dd4a6731c6c1d6514187be0f948a591db07593b5e0449181103915ee02c857b1039360e9419105203d19463288d8319f138166128d4d1a762fa46294c2f805600c46174d839b0634426e5cce5091633aa6c1c73319e9346e2e18504943f287c19683291425287e5068333143d2e165a48333170931de6e58e05240e31da615cc2b1b0635fc68d805b0cb249da64fd1410195300e02693388ca303243288c9f26ba13445ffc4ef17fe125c248935497ff300c2448bfe980f301c24b84991b3d301e603849317fd327e66c8be78daa3402328ccd917ce4d749ab8651005604cc76b8c9f26924d3264fced717ce33649ae93570ca2086410b825308b2009c026813307d20f7c27887b126c21dbc85e879326ca129c36a8c7300aa210c6a68697218e213c2ae8c73193e331c421816303da35340df838f22514d9636a8deea6c7015402b8c69109e31229b0c02b000a475404481eb18d2015c8d78c48a69b1b546e34ed797ce4d749ab86510056086410b913f1dae4d5432584f709de318c8ea8771221e117a76bcbe719b24d749ab865102664d32328c219042e44fc66c8c2f1822310401884ef18664d243288ed6a6bf1b7c61a535d8b7a086410b935726b744fc2725359a35e32d29abc69b05654d3601593489daf04b40998c1a98231b5466c4bf58b8613f25f3ccd917ce1b546084be9816604a476b4be797ce2ffc66c8be90dbe301a5f4c4ef180613dc91c806117d12f9e5f38cd9042e086489f8bf523e61b5489a8c11109a086410b913f17ea19348df934ca6ab13bc6cd5351809e47129a7c38103594d3660186df09de301a91ec6ab230948261298255055946be10b82150ae607828bac64b0c9a35740288d18a02319cc34e4ddf842e086431f91ae9ba3196c35f4d9986e20e544b74c9b842e08649044c838022004c1f285c70d5648f2064ccd9019233f2623c05703da021a497c0b30252032a064c92f01922fc42de804509d530f6675848919f1032606486db187230dc3998c468ca304e427b8c34819330f44978c8326ae366406486db09ee31b2064c05b08a204cc167802901661b6c3288da700a2013c6948c9b0496098c3d987b70f761d3c3bf8777019205cc04346518266122c3284d9989de1b6c6e04d75892e117a653c49909f63702641c5bd09d2320c32990110f761ddc61e892f005213bc653927723aa016c27b8c62994f194c80887bb0eee04cc0148d7500b6122c0438ca71b46013c64b81f31b15329e2de8d9903e613ac0278733194d36663998d989aeb36f43998dd09907085c2de821919064d3403f82aa9ae3117c8ba8088990735c461e8133059e24bc014829b1bbe31440598d751905377e27b86dd1ead320e02a80290112320c93f4d758ee21df40654d718536346a690c4f11bbd32ae2f4931c990707cc0f88c831a4a32ac02791db1a3e122c6904d2b843208549a84c7182e61d7261ec6d11a0124be2de8219042e4d344974c2388b21412497cd7118e20f5c1f482ed042e0f7c2de821909d213ac22b802704aa0c6c6ba9255125e34ac6118c3c9a570b2c1678d2aa4ab) (ReplayFast.packedGroup 6 0x202403e8cfd09be11640418b8519b20fa41ef805300f201d4619831917d24954603803101121dc43b7910f217a117c5ff861f0e5a0a146ab4c07996a34dc6d68d7f0cfa460a5ffc03108be187c32a82851aa12fa634491b68f2734b43c98dac933f345469b8793805e1e4a404c08319b2200405280c91012014c00d8db9170a01e403a8c349013029400d80c919b2020c67e807d00fe0fa41ef899f10121a245c280750632056451091b724a92026052880119b201f467e828b1011267e8ab80a51002336403e8cfd094620243428c0690131b5c6e3480180fa2004015802d101230bc60e84b5186d202667e8809100121a626884d9185d200667e8bff09b24d845ff847119b233f403e865b0b861aac35f84d909be0b1c17280e510d213fc61c899f027234fc4008be8933f016c4cf935c9873086410a831700e6048a619c139187121a602d8f571a3e04e44344c2b80364632610c0b324c52ffe052847100fa33f4145936119fa01f423880a50516016c06480890ede42f466c84d117fe308402d80890ede456414d92070ee244d42388c2b204231dc3988c372506368a610c4711c0a495493c4bff80b60324044876f217a02940398d01103a3352145c3e907be1aac34286cb17fe13dc1454bff8b862ffc3654c1b99fa084c10c80ef058e0b9468c86591823117c8829154980f170c8db8bff823e13fa5cdc2e50555020e0418cd8895b0bcc3da40838016029404184ad183529e63998d10895b33f403e800b095a02923dac6831ff90ef61de848b092a36e21decd9b091e367a041c07f010609ec1de47938f260222256c65b0d5603ac35f408380fa002c052804900960fa41ef808319aa12b427887b1222645043da800b014a011c63f47b594f204b463444ad99aa020c03e800b014a01240238cfd095a1ed409c8dd48f6b33f403e800b014a011c024808319aa12b402587b514f3368c6928d8b0cb249f246bc6592015210e42189e102f627ca421c18302fa276a3dac07d001602940418cd519fa011c02484ad192d1e4e3b8910f203d12b6344800b07ae170c1f2914b23b612b46418503070645048898113148e04e46498f571bca32ec6c3836f072e2e6a1dec00b014a0124155408380fa002c0528049008e012c03f83bd01060aac03e800b090a428c0528049008e012c01483e907ae0f7c1f2879309de13c43d891130e360e0c8a083ad18d2349464b8def1b16073c17e836f03e629e23c9c495269a324c7ab91db0cb232ec6c38c470f6a402a041c49519fa13646498083010a125424290a30aba4d347ab914b23b619646f28cbb02c6361c80583970ec71ecc3c981be877b002c05280470096323469b8763077a04e409688431b3d1d8e6108da2877b002c05280490096347c0238c8d00fa00a41f483df0ec64d3427887b11afe317c889836f24fe0e3c1de4763a3b632d402b922f0e6236c203ec07f19fa01f43b184df26d2235c24b8c0717fe3042610c1eb03da4d6246bc76300fa33f426f8da7092a13646ec476399f201f467e88d70ec600c45f44c118daa36b2421c4f118bd1d8e60888d70ec630842778d3f00b230cc27784fb18ca04b49a988429843304446b876300fa30846b28c2989b233f2610cc2924aa308402a8c63198304b40444c638ede42f492e9372985303c4610c6d51841304646b876318523364631812d1821318e27d84ef1aca30e60968c6498531d8c03e88d719fa30a43b8910f187130ce2778d6498531a5c0448055185213ec608cc11184130a602a936318c930862e185bd0b8e348489c48d78dbe33623b1c07d19fa308446b8763101300c426f8ce48ec733f4109821918521b7c619812509b203bc61c82c705ca20243b18f5698671b7c9a48c32987320d45f44c3399fa13646dc4c2999fa002c06f8c29221e20d436f8be8985330a4406922d19d530a610c821500b6016402a8d3b18c60c5c09148d799fa358402d8c2911ae02243b8910f09b2137c6b291431ab930a602d8cfd11ae049467e8213043230a426c80ef09be359416382e51aba450c68c88090ec71d8c14f4c29809635748ba86752025308603e8c1b99fa170c26c84fc97d3136426f8d9e91af00c426f8d5c80fb029403e807311ae2fa49b98d3097d3029403e807311ae33f4668937f17d2306c0159346983719dc0528053019202243b790bd24ba306c17d91711ac1306e33b80c922e2371a5f4c0a500a603246b68c391a8e37dc0158ed691af01f427b80a500fa01cc66880c911ae2fa46e08c391a8e00ac9014be999a201f446b80c917d219d48b8802b26be30a25f4ccd11ac21b7c6dc48d791ae37642488db880fb33440528053019233f403e8dc11ac2318c61980b326fa47543b790bd0f0248a469d810105e60bf48dc8dc680fb029402980c900fa124433a91ef0cea124460d918f184120d6325845e80fb029402980c919fa35b461c8c6d00564dec044876f217a01f466080771a8e1a0c41a407d99fa35b46368c39014a4dec5f48df70192334403f81b100fa1a4492382f3236d491e67e937b00a600ac044876f0f02491a145c28b06314dfe9bf849126f74dec2478dd8a6ff37049bec499092e36e42688d9aa6f7124424584d11b4d481e62892071a594da66b684971ab9315e33e881d050a0c0c62b4cd1814a01ec03f82b0986b319465d8c351a7e)) (q (ReplayFast.packedGroup 6 0x1784946489d809e227262dc079234d2096032882498af10cc8a74821842620823fec2150ff9314e205822a983b17dc60e46258cca18925c2c4591709314603d90c6989301448dd4c41884e4caa61cc43b045a02dc8904c3786b2068c1c34c35880a175c3ce90b504424a848624c338ba605ec2028220985f0a248d84c298a2a140a612c3f5066210c2610c5d5210530762168121048d306e8fc84e4982303849754c0781c64c1a5ffc5e710fd2fd60ed926097e30d6420692c48897112c11b4651816600cc3284be98bd606d411b4867866a219a5cdc5f714f3044485c4a458852391a512c1c908560ea2510c3e307a6099c174499f86360c7c05b929c92bf10341339291254925762eb822292b71454274489584461e9443e8746910f013c2a192b890d3178c1164809880a088a3c9c3910609189602482e504f1187e2e484cf0a05171e26d85c88af700bc326886c88c3443c89a84608963473c2f9865d0b1212b62ef913c8517177c7f8426580d605a40fd81e482930dd4132409588ca132a041c393050d01f603e8bf101060254052c0690291025667e809501060a2c0498c07042e170c2de8219014a136426f8615095a11645c2802719de0f7c1f483191ad231a46a182f90a122592256cdbd1b46121c6ea428b8106301c67e82170b86086404980a509b202ac9ba8cd9189a0f7c12a933f12ba0be466a4083980e33f410b82190516029426c84df01060954013845905421892041cc070432084c14580a501de0b1c67e84df1002020c2428215095a411c9b282f312be12f44cf44ad851602946038cfd1002020c24284df10d2086410980ef058e13641f4821707be0c6425684b126da224c44a80268963020c2428cfd180e0a2c05284d91002137c10c821301de0b1c4348809097a12c45cd8da6895b187c25e857a8517026c041c0951ad2025425680a501920f7c03683e900d20c64145808300de170c2e3806b0b0633f410a93710f26221c04b8a44910f32b417c8c488f2737a42688793091a36f2145c06f0b86171c0358583042a28944ff8097110e277a041c4ad014a01bc67e828b00de020a256cc07012a33f42e185c709b2200426f84ad193601bc036806900d6160c0b088091bd21a1468d48098432084c07782c719fa200443484bd17fd12b667e8c0709be200426c84ad0c4a11645c282ac8c4b33f410c821301de0b1c40080951bd221a45f48d291b4e12f632c895a895b301c67e8219042603bc35d84d9095a12f41458bf4897b025467e8c0709b2200426f8219042603bc35d84ad0542085c1eb85c307be16f41f285c7042a02bc688872d0e4e15441c28581075606b40f48206895b0a841f485c307be01bc9b283190d96140a22fc659007a202204ac09508be301c03784af1936120c256859b015d12b622f809500de11646038b850c4a029467e84d9095a170c0a1850319f203949ab44ad8d360ab2254c3ad2225025603e8bf1095a33f460380950952029426f8cd9144212f40528cfd0b8613fc089880117d1288610a85c3043213fc0a48122897b4ddc6dc84891b3d12a67938095812a29e467e83e907be134426c84a9014a01b40348319144212f466c4a2180d2313225ec06d26f2335417c8093144112b653c8cf8812b29e42e1848508be12dc25e8c07012a35b46e08c11095a351c27f85c3029230e427e44ad9822086410a8067204631b40a484ad0245304603680691a8e408c6364c07801600fc0524095980e025460d4801842608646084095812a20040524c1b99fa084c10c8ddf18230b940774c079bbe12144008be910d12ffe6cd8d372046317a5f4c213043203bc1638b9b0c96256c7554b9b8dbe367a4cfcd9b0f6a34da4afc5c30b7a171c77e8d150f6b019c3da495b807a3042434cd191aba00f460d467b80ce19ea400c5c31001202642983751eb520060a184fe8f274d3c6b2461f9b3e04c462f457b9eae04c4628445f80fa2fc21dec03d0cb24552041c5c300d2141203eccfd08be020c03e857b0c3e170c1de80730a09187e14583bd814a137c26c83bc8af733f403e808300fe15ec1459357173602922bdc08317ea33f422f808309a2372a254c4d90191020e041807d19fa0fa42e183df08b22e1425480a500ea0c645f4850308b2020c5c2807d0af6350c3998d568af701f466c845901062e1425480c9014a01e403a8cfd07be0fa418c8be910d215ec0298a79197a329c6c5457b98a631cc624857b03e2316a254c45901062e1403f8217043212a403a802704a60aaa254ccfd08b2020c5c2807d0d120fa41ef8319236e170c614850288bf33640418cfd00fa0fa410b83df0432117c434861f08b22e1425484f1063213bc92a895d004e014c03c84d907be0fa418c925512b6257c1f280c901121dc43b790bd0f021e4c62b8c2518a632b461083a916f91e4e2e185bd0b8e31046a6913924d2331a22fc45f0c3f2004675445f901233640418cfd08b22e1426f861f08be4d940928bff19ca11645c28219042e009c129899f006202243b790bd103a13ec3c94bff80b2335222fc45901062e1422f805900aa314a22fc3df08b2020c5c283e9063233646198219042e187c013880900fa33f426f845f18be34dc17c86a512b9117e1298cfd09be11640418b8519b200c404487710ede443c85e899f203e117c9b692748c3f) (ReplayFast.packedGroup 6 0x345634886ca912b345444a8bd8a6e344e477d536d880a434a44ac345112a429457c53698a5a1c4c37f8df6a6cb3dec1ca8fa2a6c7166c2c34e678912399a9b0c35907514d7e2fb935d8aca01c485c5359881a067c0738226a6a73d9c75a83031f112256133840d080a225464683830de605c4862885721a522562eb840507c6288487386b31129446e88d904705d94d3e23d934d8be613f29a3c03f015d34fe2f08d3ea67f05c41c1531f801a048a984c5330b910dee1bd83eea593143409f52478bee159492390b8a58b01cc03b8eaca55b1b2c7f452a58b36082a8d9c40523654a862868789027d4a762138440a52b121434e4d15885e3452948c74d1f4534568528d14a51b03b417352818e36076c1d6527d836215926cfc5e11b3d48fe076923e9a2b0cdc68a526186b209d486b873f24c1432620b83b908693456864874d1a2949e619c8f7ca4eb1fcc7b75269954230840428bdea4c70fe43a2526186b2435c2148741052549762cd81cb040d49562f98c50a4971c1c0ce838885df10341778382a48f070489c52398b4a0832917c7a91ac148ae0638e8aa40f09b41c151fb84da0e22361c25b07090ae615c86c30611473e0cc83829bd303e46f4518d8096154a8a7c06900e2081257acf23231a0d648e78337229e0fe41448c2f144a06c40e791fb083610dc3f887f3215e1e7411b85eb15e947ee5838d21156146368e7833707f22dc48fd8417086e1fcc3ce918ca3f7348456e51f988f614028f7c5b909d545063ce833123b52bd68a08af4a3b71fcc21b51d384b237ba8e7c3370e9a34548a751c3839630728ddcd111a26435a44ac0bd112946d642b895ca29f04943a68337229e36b28d9d0b50f3a434c8628171235f1bcc76b514f881a453c19b90c997323dbc3f990b50f3a10341fc8af90bae30d44ae874707c602f435990c8a34f172c865518f8e820b041f74275881a09d438283849bd3084485787d31bd21f9a8c6cb711a6e2be2178c70b05e1460e0e3924aa2eb2d346908acea2cb1ae415b82d4a29f06548a5c0ed044d450e3798c8ca28334dc5b6513d83824aba89cc11d236543de2eb8746a1ab108411c50c7a16a1d1a08fc11f2455427610b835b21a93a062eb84052026088208dc11b1d01407e0cf931e9ac303e42108d60a027215c8625011831a067c013500ba1d210da7fed0b1086d3fce85882389eb7106420d8b129e4f1aac1744cd5a33e082a350c59719a9119e38286a108cd3bf605e895c88cf09d435e84669daf099c1c44a9d9fd23f7c3668fe494cf2a740de8a669d570f8c1ea83849d0304540134e478aca438c0f24bc795162f1c0da8b249c0b06dc7864df786ba1bc23afc75f10a5252e4a4894b0c8537be1ad80269b4f177c6d34de9860a0e641194de5831a009a162d0ef058a0fba6efc32b06622d326ecc0492369371e20c8dc69bab43a421c4dcb9d023a2c7c1812b1d69371e20b8b809b8304d47454dbd86ba0fba1c5c2ef071536e61f790ef0582190a6d8c5e31f9a13641164dad869a3e3a6d3c46509c5368e23285a30aad367e0d1822e9b370cac7b74c398bc230e26c5c2c10d61361e28984e69aff05c43798d1f8b42347a6b6c41721d535a63fd84349acb42fc9194d618bd608e26aec41b0471355e05e8d518a2644426a6c51309d1351e20880ed05d9349607890b89a3703e40d982329a2b0ce47c74c21976e349468d8bd90e9a0cdc6108d1516e2178c698cd2115f1349668d8bd91a4a1d3469885cb0b7a16ec1fc840d1a8e10dc3f9879d0bc62be41118c35017a0f8c8644d478832105c5cc90d71795317e2078c5e9a8706f42f582369a7f10340d180ed045d34ee2ad8be49a6f175c8414d2986b20a241d54d2586460cac1988b9916e2099c15e90a688cf119c3364d1f88ca155a68dcbd907f21d3419b8d1b0d66308468a8b711a422be468f8aa11a4a2f2c84e87f3216a1d1c35285d30e7a16845f14d25881e084c35983f906b230dc1c28be30cca174c35f87470e821ab443e83ef0ff6105421b4d21a1b2175c42b90829a2b2f6468f8d25154130861fc89d913aa1c1c38286ff1a2a2f8c43d887d0ed61fec7b784371732105420d841716822f2c10a835905261d0435690d707de2dc42078c2115f10a4e3218d1905260eaa68dcd1b1a4234a4698cb711a5b1ae47f24d2997b234967d183b91a4a2f2a177c3e305dd34961ac8c8c9a43346c5508d1f8b561a9439e4d1b97b20fe437987071a2a2f8c43b887910f621f42e988290fa21dac3fd8f6f086e2e641e4841b082e2d045e583591a36076c0e48be515424c3c619817115f2103c1178383017a099c4248b709a370d646174d158de61c1c68a87449a331c5438c86428a8b0d642a24d158ba62f8a680c40f087533e613382b299ab11ec2c34cd1880a4a52653c059194d331e32c8ff2997b122491c4cbb801a470a61bc707186d32d62f390e0995b192480841498cae05225f3c05b17cd326e1ff9164992f14bc9844c47805a311a649c3fd21ed00160158004991b10349524c8380be47ea1abc25106ad0aee12782ba8fd3114c3f444cd88a613323e5c4530f951f6622987d898ff07bc8e94c298bde30a24aec40512b9256e2ed895a98ef00f480f480180922002639c06724f131b603c91ae98d30d049564c658ba64b22429c03b10a5318e035928098bf)))) (q (q (q (ReplayFast.packedGroup 6 0x1d261ff8748883b10745ec4447832e452a20ec61d0192102c22380c925ca10745e58b99276e0d445b8833508061ae415b8d0f24ad4b9697280c8a7eb1f3c3ac836b05a94fb635c8403216a4f9c2d88746a7d343ec35593e8a4af4e4c92b53e7856e100c3e7875906ce45929efc3bb1baa324a221c26908854f161448a24a5233d44869d3c521a545d60bc81a51dcd34ee00f801902450f361e6834f22ea0c12698c6b305d5110e07582e6819334c4064844315f209145a08bd90d862edc69d8bcb076a4a4269dcbd908360ce43618bb7057a0a2452280f125224f1c3d48239046617ac0d88d3aa70321543f9531386a20f3a90bc361075547ae2db8502a16f14c43784d1ba42e0aaa1bcc6f90ba605f41bc444381921d6c69843cf876e0dda13bc339057a048452240958d4a168404a40c984ee032457c8b9916821b0c5db842f0e9a4fc46cd8d131a222f8c3f890af2625032613b8d3117b22be42eb8b99168203e41a2840927021b0c5db83fd27ae2f2c68d93c312ba434c6498be3017a05c455085df01920f3c6b0823904662f942f281b1216e1c848f540c9868a257405e80c90d862edc1fe93c317c6177c2eb8c9315421694869817108122e645a0844307ba0f8417686b326261ea485a87490de63fc42aa873727be1cf2989c5df1ac23fc45f24d1b8d862edc1a880f907fa083c3cd87a5215e1f9c43e8d1b1ac208e411982b515422f942f2859b0362175c20483fd13aa27649f890c50e8e2f8c37986b30a4e177c85b82ed0b06062c0cd80d926254f5e204834525a109de13b8b98a01f434c862817127ad09de9f6841d27ce1b0c57c8bcb176e2f641fb83b5065610c43f9879d27862f8c2eb8c9315421d342d283f7083a0cac21887f30f3a434c85a8277218a1bcc1ba873d054a403a9f9c17d15e14fc69e1885718c909de195827727e2366a9f7c3bb26fe324a9f6d3ed27dd35a69e38d688e77166c38d873aa7e34f1c3f953efa7ce4e2c19b832f17114fb69f386c306461d3457c8b99176e2f641ff85d71ede1fcc3ce90b5278e4f0c8698c93218a2f8c0b88aa106ea16940e493eca4eb4f1c93a53eda01e0a8c10453eb84d203ac17553e98c521b2a9f3cd3127cb0d1421390f2a7c70d7c1d64c7388a231ca9f0c41717954f7e34f85290e3d4f762f58be4a7b72f641dd8aa0888f109422352658d12190a20ec41d173131ce033926518e54f6635282b0a7a74f4c52250c79b3642cc3f985af218d4f5e37990b6a7ab107c3ef90af073a08cc13d80f106314f4e1f18c2ea78f10149e353d186be30ba9e7c2a50e794f3604281f4a7970a4418c47af8dfa46521e7c4050bae083c3d487af216a1d1c86286b306da0bb415a83cea7931acc27353c78f3a42d4869837321894f161ba90c4a7870ff42ea818304414b5e2eb818325ad4f063f993bf882e10d242ac4050bae1e7485a88549a87107c6a1485592ba21543a353bd8d0e1c7a9ddc79d04414ede3618bb68e071c0c32153b388b6115c2a852698092011c1c15207825e38c28e7c17b1c29454e1c3804d07093086010801301dd09b613691ce95eb177c27548958b56132a361d3b70d864ecc1ac889506ca04943a68c2f17b22bd46988c2124d2481c8a98e44a7730cfc8f853b3a76e4ecc3a68fa317962f641dc8aa0a76f1b0c9dac40721f14ece791889527664ed4361833f21514ed63618895084a4ece57a8b611a422b9a9d8c5130bea11ec09084fe9a6334c45b84b3d836e06cc59e53af88ca447213bc74d2069067e0cf827707114eb616180ba8637095c12a831aa75747043a153a98cca1afa382c3590e0a1bfc14951ff8e8247fa9d3c6c70d92190a9d2c5270b1e4e8e2ef84650aa14e860eb81d1004d4e7e2ef90b69b7b1cfc6de501f8bc6103c80f539d8f3a420a9cdc52f0b91481e207819f240d4e661fa8436a2eb09ec1d44de58f5602040fb479398be103c10985e31e46208465d8de48d871b0c3c9874d084e45d42fb90b9022e4d7420789d513b2178c9cac8211bcb379468052f58de605c4987528188564a026f4c2130bc622923e6c7070bc24e52361c79322ea103c44a874d16e22e64193938108061f341ac8423186e2d045f186b90ba61d1c4388879215e1f4497a91650de61b0a3e6d175056e4e04193840f08062d046f486b90f9a21c496d8747017a174c6cf8be29bbf0e0c33483868f271e4c44a8125069a377c7c7539788560eaa969c07903c9377e6ef92d317114e560d190b68f2745d4207937316824e5444a9175081e2dc45cc879308894bd620180f9056e0c9c11c82330b5e06c435c93610e9209ec97a88708f274dcc9c084231a3603e415b8327042207ac0928403179606cc3c98eb71e1a01c48239127044d4e565508f2322e94e4e05e91089a37346c5e552d386560c9c5b051fb8cca43ea13fc19923f509f613f827d25a54e4603881dea16f164485b53838bea091a8bac895270645d29c7d0cd086d4e361a6938b8e9a3e3a9c4d0cd21894e1e21390b8a70b177c271441d883a2f2a6f4cde917954e0e44a8b71065e2be415b80c71a6e1e843e88848a027404c69b47938f521eb43ac87d70f254e062108b40a6ff43a421a444b8a4a17ac225537d857a0ce417453778baa4dda9bdc1c71df54de62ea83f726ef05ec110533f84b64cfa9bac013004a069a9b9c4270889) (ReplayFast.packedGroup 6 0x358aa63c2a305320a9c42594c71ade34cc33b8eaf1af21a743258d5f0cce35aaa63c84b05460a6415394b919f553163a0873f04a6115c3358642a97f0be427d8c6ea9731d0439f825329721164a5f866b0c861a3c36d86d50dbe530e70084d11bc152fe22c87410e7e094ca5f86430cde1a3c40786d51b5d52fe3328669297619dc36d8d4aa9771b6c7578e02a9730fac1f094b929765304a5f82f30632530c36f84f71a81530e75787b51b9a36fc3978dd2a97f5304a5f8d851a6a1b7c6c484f720463172a60c6750cee34f2a5fc741297e1a3436554bf9d5e52fca608e0d1be6383e3978e0ea9830e54935864b23ea3672a5fcd3d295a34e2a5dc7410e7e094c22b866b0c8619bca5d54bd8dbe3502a5dc6db1d5e52ec36f94b4a977199c70184d10dbe378aa5cd4b90daa3722a5cc6d50db63804a568daf09a21b7c6f054b79b2213446c454b59bda13446eb54b39b8636a42458c0ca963192c3248db2a95f0b348aa54ad8c9612248df54ab8816089a23cc0650abe11e23afc3730ebd0f1620c832d086e0f1418454a98a1e03e4a5154a7883617a43f254a588061ae49aa54a38bd2173ca0e54a18bd24d52a4fc17b26da52768858bfe9bcb06cc7dd83b71bc9526e393872b1fb11f0e641892f0efe1f0a3f0c7e123f9526603480aea92f1c9c7d151898d064622805d00b2141502e205940aa92b177c2a84445880e515c22252378b9a179c98792370bf9315e1f983330d72315aa49c1b3083e4c6a1c5c40d04ce0e2aa48c83b27931e7485a895d114602f49e45201a6da480411b548f992648045f4548d86664e6294fc359253d522e1fc83330d724ad49cc54898dc61da441f52d598ca1be496a548787fa088299ec7fb087132ee1098cba8e07107c381513d831644f261bc40f186d052601c8148a16f0ff499e499f82324eb21b1c363216d0f5e1f4807d0d660f5c17647bf80ce1efa18dc31b133d03f602e80fc8f2f019c3cb53558b9e4d52a3ac3f728e952162b9945ca907106420b8b829cbf397c2498e76a903100c3a2547f8802088aa3ec3d1075951ee1fc91c8a8f31a4c38f54778b56166c2415475a6fe088a7fbc1891fed51ce2f485e7167d51c62e785fea8df1e74619546d8a8e0e1aa0dc0f9283551ae2f48a0aa8d317a48ae546788362fa2a32c077235942b661a895d07c642b2a31c0f921a951862e08502a8bf17cc2c145058b7e1412a2ec0790905516e00a800b01dd1e9e3d38600a32b1a5c3214ebd8bd21e6c3ce90af107608e409886009d6b31448b082ae9c273ad48ca8e1302723af2a2cc6290905515e1ed83d10709515630187550871514e3838558a8a305ac0d3544584a65112a27c459289b170427e4d9f881e367a767c52b1d9d07e604281f88e030d743805071892e41c2a25c1a7071151268b082db09cd511e1fb8222a88b095c1745443a44a1ce2a20c05b197950fe359807c9fef14bc7fb4327864e2aec1958ab4864f0cc41938ac8a87b1974237543b8b9e3842a1cc8310e8938461fc87989b8338446e0530986b60f9c1ae9308a86f103c8e98387070a094c80854358bc6138aa19c3f9269550c60d8931aa46b094c91a520784a6481aa17d42f11260c94447542f86620cac496542d81be009a767c35b1d9d3fde1ad8ff6a857106c21b51959d6a04b40988e388e031c048ca5429801a002c0914db9881a36e2a10cf851f861b7c7e7520784aa0aaa840d081211a12447374f839d6e3e540958e8c8f4f1e9c11b4eb59d6a481c7c1531b8bd24c6c11b4e9380c6020a718c199031244e24fec9fd284138467088e93026638e2708c137027238426e0cf831b8238c2a13c4830c6614caa12c07100e64d826f7c40f042643bc6f783ee9eeb0bf417c8f74a847433421c542196022c341938a04a71f0fe49c7926290d3038c43449fda8422bec19589fca8430c9419889fea83f17a420d941d8c021e9c11c541b884232aa98ec5e908364c72a0cd0311c9607cc78054178fde180a2b0c5e70ac150560888240a827044499642ff8842084417f47038bd606f411d46fd8dfa1c0aa08c0e50a2e452298ac0a72629503e20d8b40a81b10845f450f783523b9a698c5a5223e083253cc4050f3a42d44ae90f7017a34c21cec5f7084e29e217fd0af0fbe1f9c11982ff0739441642b90d8978f0a249654a6794ce2f1a46bd10511ad502e2f0822c804334ec0108642a63f01a498f80aea8130a249268a44a80f01dc894539187263c7259ecc2b2721299e59e8a66a80b039c0c98226a80712148fa4c2b803a005c09140219856008409153f389f613dc26053db84f2013410653d5841e084455853d18bc6064ca0153cf83864f4293ec5f724f94f16383929ea29710448a5525383664f5277fc4271e511d0e0bc93f2888f17d48f442c987f60b241b8836724a5107620e80c91f4610bc19b938b085e1b0c5db93db0e86104419c8b991b361fcc85a8c65088e2f8a3a1c42f0d862edc1da8bcb27b60cdc1f98125069a2dc435c85e30e8621e443e87d10ff610dc1e4841b10922d0405e93c507a608b23a1cc650e862f8c379837306e216940cb93cf1dfd500e0748228a803076c60e53ff96ee0ed45c053fda7f21c229fdc3f90e8d4fe6389852d0b014fde2f08ff0a6f744e49bd8026a2bf1a4c8af53b782fa4c3a972c41f1795495e15b83fb0eb1)) (q (ReplayFast.packedGroup 6 0x21d460240039c46208c0018c0d17f23c9460040039046000c4cb48238e7e330c6668cb9196e530438f855d08ee47b4a564003872607c400188231d0a370a001c73f0f8a1f1c3ca87770006022c2ae80310e3e36d24cbcd49195e34f469c81f10c9649b22c1c2811c460bf4152866f0b0635245fc8caf1a7a3554248868d1a9e265c3bb88511d5e35143928d52932f07c424880050116309c0188d390da6134c6a045838cde0a0471182fd054a160c3468dfd182e33346e784911d0a07c43e390bd0eee212c420c00501163abc622802d1c1a0b6c6018ca48b0719bc1408e2305fa0a941f383e107521a642c1839317de330c65c8491108e210243ac485050230345f7848923a230045f6854922c1160e2c18c611b7d160e3379233217a212c15282810b0621065f78cc309223abc66787211995160e2c1848523c5160e5e085830e5237ac2488c0a8b0737fc2488c1885fb0a04158869f04a60f9c1f083a905020ac432f82fd0e821cfc2e085c5298a190c22c858b0b061cc439986a513721c643cb8dd310ea122c65b8d811b66157c420487597fa2fbc1ca855f132d1e5e60b8dcf091636d238ccbf91a7a122c69c46879a6a32cc6c288331b2d160e22c84ab095f1a944dc44ab981636fc2458da485fb1d0439f85c10d0e1c7c321872b26890a0614c82a305020bf425584af0f2e160c34994c510ea13bc38c48759b4a124c6eb45838f2e0f9c1f083a90e7e17042e285830e3e1a3438c4797a48621d4a6283e707c20ea439487170f2e35f243acc61091231723cbc73f0e3e1ca43468874895f12ac17e8281090a0a8c14c83d907c212bc63a879718f22e746e98ca38c2631ee220874c973b122467347978b8217142c5804307b20f9c33591610cce14d42a4838704f2452c3cb8d971aaa333456dcca518fe38323cbc3d907ce0e1ca6083e10752312c69a8cb31b0a322c6ca839b0abe058c3cb8b9d02f22b6a625d4c1189632bc69e8c871aa60e5c2af83731739312e1ca8c4b199631ec65c864906e61ba442f91fc98973a143e2881f1896157c6e68c7f1921312e1ca91d1173a1c4437a8ca2895f0bf415184af18953256335889c989733c436f8cda895f0bf415184ef19b61b5468144ab8502121414c804307c20f9c03584ab244a0eac64a81ff0ae64054257925b03c6312ca304d6b89de368264ac281090a12ac912845905fa0a8c15387410e7e094c39c86690c861a3c38ccd6b0daa37c2255c2a305320a0417e8719192a53142e085c5095634ce38b8580895712140218719192a458480a85750a9212aa64acce7091233b238cc48500860f841f387190756099463a81ff202a078c2558c4b18f331e424684931b3931e66dd84891b41312e2e083e1029642e2255d4c1090a010c1f583d907ce19ac8b086670a6a0e1c13c80e505da1acc2688c79091a379c62594b70956350464a8de3072a1ba4919837310bd31e66b186df1b7531d663a8ced091a35ac36d94b48e331c6467b4c759b7e12246d247198e3231863948dd28e3312242468719298a31763948db68e331c64346862900860fac1ec83e704ca1ca4392838704f221d46af8d6718ab134426982ec9897191c32494b11bc6134470148758daa382a17ec2a719f50a0615382fd10ea0a046e1487585fa0a9ca6382990ea23522140c2fd054e531c85e8d8f053235241518d6f10ea330c39f8c4b18de0be402f8c8305020234337838f18f237f2625c2a705320a8c17e8d6f08b2531c85e8d8f1a921d041f685c10b76094c27d8df90cfa0bec1418c4b072a457c6fe4c4b9bf235bc33286d11be921d60318823072620746e18281297e37e217ed4c722b242f4151829910ea0bf462a8677189632fc8048d8c989748a433b8c5d1966312c6308ccd072a47f41418cb905f613ec6644c61a486462c65c4c5d8cee40248f38d972486462c6c24c558532335a17ec2990546531c43a94b9109a443c17e866f0cee3184a6042fd85320a8ca638875217a1cfc17e8c55245248cc1c78c5d18ea32c63498c798afe1c7a63ad159217a2074919838f0e7e31d438f868d2316372263ac55d08ee33b262ed4c7217a207463a8c5d1b2613ec3a88d8498eb531c85e881d22b2023463c8e0909f6462c6e74c5585fa0a64a63915918aa11d469e4c5585320a8ca638875297221348878c610d1e3152630c3e707c20a6463083ab08b2010c3a0873f0b76171412994c50c8634e4334826f1aa6214c643826503f605a42b98ea898c3490c6a242fd854e0a6415194c710ea42f439f82fd18c21a4c921857f244a531438f838f1a8a48a414182fb18d64fcc6814c6185322df262cc32f13c90bf614c82fd16fb33b40338cd6895735040338dba85fb0a6415194c710ea0bf45be84aa98ab1b546a74b7d89e252f42788b7d0dbe36225bec3950dbe379a255c2fd05320a8ca638875217a335c9148c79072a317217ec3e707c20a641d582a3298e21d485e83eb18b20c6425582fd24520bec63a868f298a440463042fd98aa0bf46a7868f298a440469c44ab85062df462a84ab015635040988a1c98b30a64a6390bd18b20a0c66b4c598532335c14c82a3298e21d417d83e707c20eac25784fb1be121d685e83e107ce34cc6ad8e85196253241d58d7b072a02348fe805f1ac631646b584af895e15cc0ff8874a99335ac8ac92432316) (ReplayFast.packedGroup 6 0x23c69e8d5300f2214c6a28c870ae605a40fe81e48a9f125c32580310a9e19cc87f869c8a9f19a424b864b0e821cfc1f685c10b76094c2a784590c86457c337869d109a21448878777240a0f0429a83810e11153e6e787251b7d0f066aa8ca500b207cc2c142fd8e820fb42e085bb1b6a367422c915e810f00a4140869b0562021c17e867b0782000c34c81691a8a1a9c2a786470c92162c701454f80561244935886d10a207ac3bb87bf23aa01c463543c18d32153c1e046a78d4e191c3248c4309be380a353c08705fa19ec6a2849123511a666a2868d0922016c8fb802d19310f06248805b08e25314337866b0d360a0439f91610e1213241b282670702134c28f87191a8a0f04346c1f319310f06045886f0eea0bcc89583c1069919ee04382fd0922016c33d868d1aa61cbc6ac468da98a19bc343d1a51d5d19ee17e8087298a0a0434d82b10052000c343868d0e4a531433783d907ce19ec1c38c4905ba1a643534719805600b460f46a79c0e4834650469989221a643668e028cf71244a62866f02d207f42a4916109661a9c6f08de30cf6192463380710f7d1a9e248875110963abc3698e068d0f021c17e8491298a19bc01486871c1e383434ccd271d5d1a1e248921085fb021c140869b056200a45fc868705fa1cbc60c42fd80ce53141408c150c921a648b085350a922fb41b982fd182e0234374885e8d33019c24284b310ca302460b86d30d1a304a343c28118150bf634682fc8d0301446954087a98a0a0434d82b1010e301434782fd8f2e304a043c2810d360ac401494c508ba162c0438d3d1b8a016432386cd1b921a346e78865090a45843e485490a8e324441b8dcc810f531433584570e820fb42e085bb04a6457c34780871c121b347f14087a98a1a3c22e80871c02353c323805910ca12148b087c9192a151c65088371c0d021e22e86cd0da61c646ee849f22c237b464a8547193a20dc7014029850200a46c094c505fa3614344868f0562021c6c742fd80523604a6282fd0d3e363a17ec0291b0253141408bfd1a6a016434d849105fa0ac223bc02b026a022217ec66f0b163644423856e805334d40148d8505fa363c1408bfd00b232f217ec28117fa00a46c2848b1a6a0a946ad84770d0a0bf223bcd5b1a6a020c17ecedf1b25020e3a086cb05e61ed2014c7410e7e094c22c80291b1e197c93240299a6a094c001828117fa01640148d9708b21a6c15880830d1e021e6c986cd0b163642041c64b0d020a045fe844f00b209343a0873f04a6190c33286691b22365492286e9109a212c40390bd0d4e0a146c982f30d9500a622c87410e7e0fb42e085bb244a15fc349915f090a1c7c32286a3071e0a1c6c7400385021cfc1f083e707520bf4152800317fa34d46c78cb30cee00a46cb8083010e360440784771b0a1a4c38f85711b1911de33b80591096214485e91590eee47f423b81b70b05021ea62868d1b260a946c786d31b121b342688d908107125c2488d811b0a1a4ca6240298502000c5fe8d3500b232cc17e82a51b1e0f641f391e70f8e42f43bb884b0052020c2428497092236346c08d85192a3124a369160810732b46ca8c03191600b4814402985fa0a940018d8f05ba00a436c8d9080530bf415280031b1e34d465991e70f82443c1408bfd05ba0b6c6c88c2d0052021c24880831b09021e38586870107208c3668d92805300ac3238d7480070bf415282810e821cfc12980030e16020c0148d491986016404781f10f821f1c3bb88251b52113c018808b010e52cc24a84591bb621641b28833108209ac34c864290831a04126930b04f237ec32286650dd237d440386a709de37e2419c0491876049c2788c6e904b0a946a4808f0f8e1ddc0f8870b298a1a64624836510b11a661528d4900b20b6c61d802b010e049c09a8c6f1bb613c427b869880530bf401486cd0b1633fa38ccd411a7213446a5402980060bf404183e707c20ea4339858b0052352c6578d4f0c8e1b6402b81f110661a74425885122b21ddc41285830e3120ce24b84910e33208c69e40298b1619cc02c808d217a212c0148cc9198a15bc36c84970922208c65c458b8e821c62014c059011a42f442587c70eee19cc0f8885906ca162c432808b000a15bc322802904f20b7416d8c3e8b1707c442c836500b202343e387770b06121424c84910f92162c4118daf22c232542a38ca118fe381a411c68f298a35aa2c5c70b0b8217142c58d9d22c214d42a4854718951f266df8da51be21a3ca624083854a0a046068bf917de19dc041879718261a3c60288330abe21d460547978e821b34607871985ba4ea2041d1e7217a212c14087410e7e094ca628c010f9252b42498c05181211643218665181e1b342778c1280070bf415283e707c20ea4140873f0006020c60b86930e3e15c460540838e7e020c6aa86930e3e15c46a2408380b2020c33786931bfa333474281f10f8e42f43bb884b0b0636d4420848522c237cc2a4854715b5160e24b91e48107016422c87410e7e094ca6286430c8a160c38c80830e3e15c43cb4083810633323cbc059010632fa38cc73f0e31160e39f85830e3337f438f85711bd5160e39f84971b6a36942b8871e80070bf415283e707c20ea4140873f0b06531400187970e3252cc255871f2982157441189978922125c6ce48238502))) (q (q (ReplayFast.packedGroup 6 0x30d234ac45708b6447430686948d4f130430189b908ae20ec3ce90b512ba228c05e86b31b0d1a562ef93b28d27116422b86a5015a131a337c76b02e24db231fc51d0d2513064dc84050bae130431f866f0b2e169c2d585a1139223744e085250d291a66307860911491a569bb817b0d0f1e7c414853a8cdf13042eb866f1076165c343466f8a0e115c9e4463f9372130428385d708ae18fc34a866f2922141c22c85ff0d0e17942f4858f123a13fc088850f11551a5628386928cdf27042ef866e8c7f26e42608507080a175c31d86350c5a18fc22b93f10a6e20ec34a85970b561a1c34688dd26ee1e9443e88a30d663fe435c894a8d0f1a1c2ff46958b4e1306283845708b21a9426046938bb619ba346c8b30d862602343c5e70bd217942838459124213fc088850f115d19ee42b88a28a6f1e7485a936d0a6e4312306c6f302e23a02303c6131a22184c303860d1a262292337c457266a13943598647817a19168da88a2807700ec32c88d708c5022602a812f09320222311c057005e07c4045458b9f0a38ec0968ebe8b07100c35c85cf0e8d15fe2058c388adf3f3c7e1848d1f69153e32994ae897716942ab44af8bb21852254c40521d6228a23ac061245909961c7855d04c90f0602d922c8703212c8ac867517cd0bf602d802d03e6022a140c997180a1224600427199da12445f940059b8636a42438dda80070fac1f083e70502000c14d8297000a121417e869718a253141c083c1181a12546ed82711bd50f062428c510d2e0fac1f083e7092e124c605827118110e062428c510d2e0fac1f083e7180236a424c8da11b4a09c63d894850ae212a2002c00505f9021e02b81f10b05001612980030956199400282970536021c6b78d731ace1b342778d76810f094c00184ab0cca001414d8271010e0e02138cddb011f1b6c6ee40878db61b542778e00800b001400182970536094c0438669095612bc6e14087811e000c14b829b0502094c04382fd0d2e12aca62864504e20f0436c8d6f1b52330c09c803100ae35c21e0c07b0a0e0f0423a83a709761b646c744bb8dba357c6bd8d7919121ba43af44758a0e11d21e0c45902d2009c1e084758996510a1e0c5c107c215cc0fe91ad022e42e217ec00519d9021e002800304a6021c33584ab19d9021e23a83c1011e000c14b84bb0cca09c41378d911b5635cc70194bb02722134428910f0eee0bf44298977000214d464e8087198912ee23a800500060a5c12984ab095f1b7c6b144ab8e821cfc22c919488eb0014001829b0e821cfc1298dc31bea116434b86650c850f06001829b052e0f040028003052e1d041f685c10b76094c23a86df0ce6358c6bd8d7308b219948af4475800a000c14b829b0e7e35bc6e18df50dae1164332923d1bf10f0636e86d91add023e0028003052e0a6c14087410e7e094c6068bfb180a116434b86430cca1b6c607400585020014001829b181a0a5c5fd808f0782212c8ac867509563004880922c878352b42558c00874f15d41d3408f80060a6c1408005181a11c414b83d907ce1214244916d1802302460591610a8e15241c3808e800b00141c0c003053633ea002c003052e1d0439f86750922001422b866b230a0f042b7808d07021b54a6143819ae613446b3408d8dbe1b4c6bb4005892200146c0808d2959001602d8cbd095e36cc00281eb03e607c46d28c8f196e152c3de4005895e36cc00182971abe124433a805b08ea20543bc808b000a1b6c0168c311b56323c1c08624874f1cfc34a83a70e3d12be248867500b61a1a255c6df0db630242688c0e85fb192c24b9204811f31241f583d918a90236018884d0053443c41a40038052000c67d408783d6468a014c69f04a6197c04382a5011a00a414087410e7e531432182fd1b3a00c404784ab0e66374a047cd63011e1c9c6e9408f9a7a01641f083e70756373c04783950f8e263c3bb80891b7e04e425d8dba85fb0bf424584ae85fb36943998db6811b000c014828104a6303432f869f298a3004043808d182e1c9c60c408d980a2fe41ca91f508ba12ac3998c18810f1d0439f845924c9000e014800305021a6c158808705fa2fe46009003180a023402f8beb0f2e13ec609408d8502400c60286770e7e153c42590bd011a48cc60b838f1961153e1409003180a01e43258677181615cc2a78c1710ca12143cb925b1825153e94a922485fb021c140869b05620bf402d8cbd092219d42bf83c18922016c42342fd810e0a0434d82b10052000c12983c11a72367402c82fd011e42f4425858b093236842778daf0d9a153a2c5c6770aff15bc2a7c58b1b550bf66ce873f1b6a0bf42bf8693244a191438f8485071e0a1a1e0c2810d360ac432584970782443c426869d24d619c4a60858b1a9e352c27786d91a810f0600180290a9e191c24b864b240a14d41e0877710a21a7493586231aa619bc3af8c868783000c014854f0c8e125c33d83c10d1a354c4298c868d1b125c325873f00b20a1c2c1838f03e61a34648857528f119ee3258497240a14d400180290a9e191c129804d02d219bc02c82870b060e3c0f581ab04de33b43a083ed0b8216ec22c92d322be15cc6f9466f82d201343a083ed0b8216ec1298d3d1aaa1164912915f1a8a16ac13781aa8c8f125c32583e107ce1c2c33983ab0d3a2134425910f217a) (ReplayFast.packedGroup 6 0x1ee485b494b84f20aca041c10f010524de05e815a908f115c42349218836523248ec63b0c5a1afa401c8031239237620c843691af0394897461b8d7e138a226c79d1df9009631d80250c5a235c22686bf0c3622aa46bc8d7004a1b0422b89d90a1e22aca1a861b0d66254c19a94890c05235e31a863b0d960094316845908ae22ec089912d09ca138c07286be906f000c1744283a4d645cc14140258a2a0092140c2812965009646b86350c761b2c01285070a2609144ec8603107242bc4dc8797125217a441b899d1f76350c472859b13a120de9dc883691af144c467c74d11671e5c4dc48af88020b3c11148ab806e240a440c00307d60f6419d82e89007258437088aa8c37115c2f180ed09c9183e20590f8804b009437d863b0c5a115c30d40258c7618d436585bd0c1e0914030845908ae144c2618881022602a48bb912d0be6200c012801b03c2471c4724881910227644578fcd006e143c44548af8eb61d32440c63b0c5a115c61086bf09cd200e012801308ae116c9ba88030349211e2f1884690eb102c220486f88360fdc86f486d866e04fa432d46721624d2a42fc5cf2925214e19b885290b717441fb94a690a7173c1fc94a68f2f115c3cb8fb09067124472e47558eaa10d20d1c1a3106520ae210948e8a7b4f0c415853c908f038c27246938b561a4a420c51702bd20de19f84250c5a004c14484410eb60f4c13c83ab0e4e0ab241ac2b706523342419c45708b61784a2948258bc6038c1174823880e4af240ac5e325f5203e2458e3c88670ffc2198c64900f43346324805815208323e4d0e904411efe1fc90c88f7b0d6421183a88f2f11647e0879709123f7a3dcd10b0c051e9e6898d1111491de628786008eeb3f547cb83711eb11bee2de89b88d3316f4307461b8a26186ca1a468d9e464294a5289368cff20ec85a8c648cf716f434989b88983176c26046558676440a30dd0a50d7d18466fa8e010daa35ca307c03711f1182e21392148c0f11041ee82e68b8710948b545bd8b7a1e5c7e745bd8b7a115c2448fa88b7b11647da454b805e408223cc67f08f114de1a3895e88c717a420f87a68193478c7d04083885a42e2030c5db006e0184064851508c6020c28ec5a709831454899408380c223e42ee808308b233b434c91328107018431d863508b2116c2f785c9289a13fc36583170106335a231c0610192116c689861b0b4e23e42ee824a889b176c99a424b8bde1722064c21311f214742e185bd21e1018622c8060806f1164260803700c3018412580c919ea33ac24386068497116467684890f2e33ea064c0c908b6092c22686090c1e1722226c4590f2e15ba125c45b0c1618442e440c98eea181c7ec406188ae339c7d88ce50d323ea201bc457006e11647d284c10ef21e5c7d584630c0620ec3ce936d092238d47d484851f4e032485a88a3218a1bcc0308f9103fe3c3c63f8f6b06e605c414e82991efe29e41c482cf126d0186359803302e202f422b84591f4a113400d8013015e054c0a58f7f1d720b3c03080b30caa092c3ae817502e6233c1c588c484970934125853688c7032401b845708b23e9426087790f2e3eac2488e351f4e113444084630d1a054c0a58f7f1d72018405980a711ba19542a58eeb006631c22a5c4c108ae00dc22c8fa50f2e3eac2488e351f52118c34680a7019202f410d93750a9619ea32ac7c70f7648a48f985379ed60a647a94463806e115c22c8fa509821e5c7d58fa9092238d410d836527e2270429b84631dd514de012801304020692231c1790b4a2372064c03708ae11647d284c10ef21e5c7d58fa9092238d47d3848500362574747879d0f4a054441d887d2432180c8628eeb0d1a0dcc7c8403789821de43cb848500361bec24584891f8a3f3c71e8f99006e02f40a8895d24321e743d28ef3107621f430190c506e61a3201bc4c10df612243bc8797090a3f3c2458e3d1f32006c0098e97006e195490c9015015e3bcc78b81eb02c6118c41d8603019222ca231c537278e2014231465589821bec24487790f2e145c7e24463a16a14dc862865508c51bee260848508b21de47d987971f6e3f0424b8e371f6a1164394872f1f7e3e4c7de86e90ce6192c10d84590df63d5415182991f023db43dc84590036004c90c90151dda31fc78847b988b205440a58e91200e3aea37dc459004a004c01e837120421ee442d921f0df63a94776479788b21e5c7e087331f691e5e3cb848b0f7a3f64722949b0e623fbc7f68fa3054e0a847b28f7b26ca00f48fe90bf20411ef63cb848b29361cb43998e3b1faa3f5c7cb867f054e0a847ac8f71007a019c1ca8d6520411e5e22b8fb10e663ea23bcc4c108b2115c3ba87790e663ea42438fb48ef3116422b87791f4a12347d54779890e124c7db477588b2115c7d884871f811d6624b8e668193086c064467b88ae116c2ef855909d605c435982518cf64db2127c24f04a21d62370c42129511a9e45d8d9b13611a561968f6e8c7f1da437044c19372130435386950c7e27049f8868d0ef21dd44e0821b08b200940098457098602a446e81a702f63c123bcc6950d4e18fc26089b904361dd43bc8eef0b564dd23bcc9c102f616ac46e47758d4e18fc34a89c127e21a3428c89b88c0f181c6778cf10d323f3231fc63f13711a564dc85a10d291d7e203871986b2)) (q (ReplayFast.packedGroup 6 0x3b240978e42973b17342ff4651a6da19444ae49d98bae51d44ec84a8966311a407484e4910f145492782130bde176c2d385950b52001444385c923c213fc77d816d08564b4a56dc95d1146276605e86b312b5274629285e70ac503762ed80dc8027004c85d457f802615fa4e4c0132729271e00994369373004c6dc49b18026474a4cec0131c61263e0098d309313004c6f7496d8026404237ec0130df9247600993a091f3004c9bd48eb8026460a462c01326e11c1600987049177004c9d3479380261e4a459c013248d047e009811e8cc7004c89c411b8026046a162c0130589190e00992608c27004c61c431b80260c6a149c013052515ee0098d188957004c99d43c18026447a1d6c0132241034600980d0874f004c8c943738026461218fc0130c85009e0098026861719dc02c864d005e0c2c919831f01160edc795926a863f1934860430b8cee193491d41fd80de1294241828b0b11023e0979170811b05a40fe857325a601e48d6842b18b6451c2a481fd1da900160028cf71a261cbc00183e707b20e141f087290756335c6698ce11a1a23ac1ca8ba0800b001447c869b011a023c66d408d86161d0468a4005853a02340028d1311f233dc18f872f06e60f041d383ac8783000c1f383d90706080c6548a8117e607b464043ad80060eb46c28d231b9a373c648891d19590eb645d8003237e2134425913522b20f045fb8bfd22622fb2046cd1319ee000c1ec83e7053a0234138c72f0709023668988f919ee0c2c046872f063e000c6768cd319ce23ac663408d863e0f841f3804f0a9211bc314808d228a005c0b491290e520eb2046c00303d633b4669857b17e5001668988f919ee0c7c002829d04e10016255830b1a2623e467b831f0d361d0446286130b3e22cc0028d1522c6198c04648c587b20f84220874d1a2512ae46288f88617344c47c8cf7063e1704255830d061522ae292866d8ba64b52255cd1319ee12ac3368d1311f233dc18f944c8cdb0f641f08ca2895723e41448cf71a260c7c76e8cf71a260f642e083e1194613fa18fc3d907c20f9c34b8c51290a15c41d69113063e0c342ca8c7a863f1a6c39783e718a215c41f08697290a0eb4889807b04aa12ac33686630d36000c1f583e128ee165449482b30f620c7c08980af007e22aa336c00307d60f8433694770b2a24a4159831f008a044c0574929867e1d32230c16903f60104230410182620402462c69b1189247689b913092070ed49df48eb91d6338247cccfb1a261ccc67b48eb86e2341a1b9c00311d634746978373190923ae8b4837106ea322a472caef175e4fc45ed48cfa7e22cc2462c00305650dae1b592570fe522ee001864d0c9234ba002cc79000922ce6b78d67091a358a047cd030daa33ea046c323011a023a455c5bb09c9221e00985dd0bde045c44383e107b2159441090bb0875221e00985150bba084c2f785c9110e03a489c816b82d6438c1e8843a910f177410984e909ca221c8ef48a588360fdc2e882230f3a3af48ed489187762192445c4e9110e13923f2c3370a1e1f923dfc01305da0ba405b91228d4f004c21482bd06b2435c84e821907ae49a4013942527951a661f183d5070519ee00980d32859033e00980db019d18d600986652479018600791d6804b0cc49cc4013804a19ec0128061002616ac467462d857a1a62012c025131d068e287833728a9009631a862d002622ec47288ab0b9e0fe419b91c91252009441c8845105a1fec35387bf087210dc4b6899d077610544c481a306b20a244e38c2f2502451c0d889d108b31c2c65a4025804a11642ff86030bca141c27e48478a1e180a401cea310751e5e15e833d063d1bee1f983bb08691a6621692848d2717d4041462d80c218b4009874d0f2d18d600989b08c5b26e4455851f108d115e07884568027004c85288aa8c23108c80e45bd884a0cec87a445b9ef23f9c1818ec888af3dd49a9428181c20b9a01bc1b308c5004e01b80131205006e200937680272474030863500260a046f485130c2217cc2d685bc8027247400985131165004e48e85130c6a004c00d92df015e17841098281114a317c48e910708ae18b413c80bd0bca141c03089d905660c8c3088603107e1e34a5288c5112202140a044578e66115c22d872d0aa11a369ce883a8c773a447aa82d11f7118d64558c530c7618d448e8507050201844ec8de90bca17dc4018603107642d4632868c8c7718ec37d8425067e21d434987330d311bee19f84488c77109419f8875006e18ec31686bf0c6a247422c8457111623ac19a86b9209640e481e84890a2623e231ac34b004a18d421290f907aa4b8231ad2870c6a1a4c39986fa8c6b029c1a586350c5a006c00982b3056209e48f89128927f44642c1491d8c7618b422b861b004a11648ce47a788164b42140c02508b2513414085bd0c23144c4dc42818b8216ec14087330f4d0a0631d862d0d7e0a043088025123a37e43688d6e923b009436d86cd1aed1846012861085032b6c4e485bb08ae0534140891d09d630842dd910709b233fa140c9c90a262b6c4e4814d08ae16ec35984eb18420f6400d8281243210ea140c45708b20a0435c893e95b717040128c2293930094a27483787d620da4e0c48d0932396a4cbc5d30a4a05f496a498f80c227624c0c10f17e925862038eda92a7) (q (ReplayFast.packedGroup 6 0x176c1c646a98d520aea32bca79278108263ce90b515b505860b082088c770954008801904a6346c904461b883624921d9c35125ad076e12a82590856076c38d83b28c2f106c2dfc22518c915be1b88e808a9723fc9f889848867232c9f888bc876305ec0be88ee86d7094c1b5817d07623bb42458eea8763387470d8e170912387c3988e1906e238821b5c89711de02148e74283839e156a124c3fd27dd089643e87fb0df506ee0dd83b7076a234a0ddc8cb077225c2062c01100460964129838507061c1c0d34007824a18f431782550022006412c8253003e0e3c06280070de6089412483a903760e144e38389080e03bc0fd8e871d1202bc32b84850d7e3a644a782cd1d160aa41a68e9705e619dc14141bb83762612124c1bb000e1bcc1299457130906ee0928253018a001c124822503761bcc1b5801f0022144c07785e30c7a18bc25b861a86d7094c3ba42499d0e0dc474641bb844a001c37981250022094c0dd90150ee906ee12a8259044a04940088019015e289400386370492094c1d491b1084634ec1d8836b01f203cc49689590ab60cc4241896308660dc412e8f691e1a3e4c0dd8c728867094c219436b84a6001c092825504b246c41d48423082a2414489890913fa0dac1b88433869a3d3a1b5cf5119ba0dac61243b19d6e0dc4758428781de3a32112c007018a0494129825505560abc12c838f0d4a08941a68429185e0eac912872b1f2e3dc47da825323fa1f0489a8f590a9638ea112c2550022096400f842307561c9c395929308160ec2003c12504aa094c003842308520a1c2b780c50c76001c09283d10c5e004400c8641003e02bc2df8225040e10cc74a80ef032a1c22112c56f024a004400c80af03d60e3c0628007085610a41e8863704b2094c0fd81cf0706120c11286171d1a3a0c7488e8706de1f8230bc011003e3c1c0774225824a34ec12a82531ed23d3475982251dc916fe12a80110e4a40541d7456f824a001c21184290d4a0d3490444338022006400f80af04560ec60778e94850f0d34155422586de23f2003c63b018a049412a801104b2007c1d5800701de1c9474a400784aa09641d483ab018a0494317801104ae0064320801f071e084c38d87250e461c84904923506460a1c4c483ef0e1217841128229000e10cc1d8400784aa094c7e780071ee10ec603f825504b20ea40d883ab024a004400c80af076228944db856f0a0e134c0a085530f0e16fc8578617135a242e492909f13a9001e33b8535090a11944858007177d242e7c88f5310ba3baa112c2251d290a1e12a80110032094c2dd83d919a6335c67d843b0c9a19dc0fd80af090a0a1c8808b7d094a339a31dc0c5024a004412b801904b2094c00f8e9b1a0a3e7c6838f6101de10cc4e3890b1f1618ec1f782251dea0dbc499833112e118ee12a8f77085610a469d863b1d8d242e00f8011003204940628e9b01de271c68384331f3e0d341298f611a0e341431e862f04ae096421483ef0d7e08947f08ef506de1ae449948fd921603e44aa48658fe216bc92f463ba85e0be44ac44f59266230c0bc88e88867084c63340c58866049427a82311a76253c06380c5017a004400c8eb71f06049c07c8e3311da144c63780ae89eb249410a85f72186253c06380bd11fe18f431785e3146a31c411683d90a861afc2754433929e031c06280bd048a13d4219892489eb094c19f936f18f110ce4d683f50662106c47f82130bc608b41ec840f130a10cc4e193070516238443289cc818b253c12a8259071e13d463583ab07524dbc12980c5017a0494008801911fa02bc912863b0d7209541298f5d1ee647f43e0913520423f847e88731246923f647e8c7498f30b3c7ae82cb1f0d0b3e16882cf1e9d31d635c85131f8d23f606380bd0a0e04d4273846518e21ae42878e3f11fa12dc2604c718022008c2f1886a98d702f40928255002200641298423085610a469d834d055648246e584bf015d13d627a80c711fd13d663580bd260e084c12a825903d60314011864104a60e3c3f18cd30bc631bc1168e2f07a2049c09a83a91d623d5c0e7853309e931be12a82590bc628d411681fb07a20ea2635c0bd25d618bc32093070e1218f41298f6105a21afc7f04c678846102c8774c61814209a41554c5d80e201e48964c4b8e365022622c5f308f645da450c8a1046d310e2e987ea81bb17c406e4c3f88360cac7fe9462987710b48f04c398a2e13a2618c50b0c0530b60da931a984f044477d4c23836208ca610c53b02e2340260fd321027d218e2cb8862983317bc28a8618982f42e49ae8612982b179c5ce4c13803a005c4e34749a7ea1d22607c3f9256a10da606c3f7018e4504a3f4be98eca3192171d30f05c62fa2605c47b28bd18d615e831921da18d41734c098f3a42d48074c0582e21e749b645558aaa4d442a8486182264c523d5c3f30bae4fba388c79d216a4db486e87448a7b17540c1853c85c720a43d542d985b20b8c1f746e9a0421ba43d988610e2130061cb839320592ff679c83951e610b7e20e88b081470b7c35f4099814602640134bfba442218a5fcc71b039e4d8a5fbc031092a01646b84bf3859e032a319c0b7008e004a318d0b907a208b2149c63106b218cc314829297df0cc46ea908297db01546604beba452460493f4be78d561a3c18f412f9f96) (ReplayFast.packedGroup 6 0x45fa0edc4050b9e402c1ba938e82c324f41298a79107605845ff89a682c3094c53c883b0fe6101410d8435115a26141da8bff132a04c647f89850022008c09881eb077605e40d28ee882630954098828311c104c60ed88ff0ba226141d880dd07ee186ca3988e1124a16940b08435086e4f1c19187a9107608e430087e1026222da0b0c92528e6186c2e883f704a61fc43f987f9215e1e7485a87ef121608e485090d30c0206c407881710a0e05820edc98511fe231c0ed88e1216e52744e6488f90762ffa1d8c8ff111e26149f888c30761231e12a825914490ec62e883b111b24284124879d0836105c41d891913222ffc0ed89ba91874fc412a88c3278e0ed441d899105062ffc4dd48c3a7e20fdc12a825911864d2c9df8919144a2642461c3f704a627f43f9488f81ba23fc4bf93f1137d037647f80dd0866223c20b861b03b62662460d0d90666508a143c5d707ee10dc143938e915b103445648838836522a1d4c33711050a1e37987f3180a0e2206ec433050e22f4062840d07a223fc12a801900460964470894f077226641d481e101ba44144ae48bd886623fc45e92970c36223a45ec4331332105c447c5d72916223c456c25904a61dd61c2860d07050a1e47f8775050d223e206894e8eeb0fdc447861b139a24942f58775115a06c445048ad84a610cc1fb825526c2515c37989d4911f4a5c3bac999082e2762143c43311fe18dc12a80110032008c3208259003e1dd438f80c507a210341d481e1129e0a1c06ec0c701ba22da143c0dd050d1dd601180190eea07944e689991c0a23823f1c6b909511dd612a88a7075d03762f880110046094c29085db01ba18542cf872f28951ba61da83f91ada1d122dfd3651fdd13d635993fa807721cc31782550022006412c8253003e00ec0f587e12412481c352888f09ea0d94925846f0b7e271ca2b838903f648641d4863b12ea1c9c824463b8022007c07788f1113648ac49d45bf84aa094c3968723205e3ffc81a905520760e5432c803d203513d6439803b0fc2482444785bf03be13d22dfc7271f1d13d6439803b0fc24824447920704aa13d40fd83af12ea258c44d44f590e600ec3f09209111e481c27a88ad1f0913d6439888f03d61f8ca4d81ff0e6d077e3968f8e807718ec2df80110046094c3ba81a503be3d947c78ef909ea0ec416582cd0a6a3a7c7f284df1f6200ec7d141df8b7e1dd490486e903bd22b6399920883bf21cc0dd80230022069400c82530e5a1ccc7be88ad0632077c77491c71ea23e7c1ba88ca8dd321cc0118011034a18f431b825504a60e3c904872d0e4e24241d788ad0d96229c7738f890aba3df47a78f8b1f1a00e433c86e88eeb16fc439863d0c5e0954062920907a21afc3ba8f7d1f1e3e1c39391470d72270a3bac0c507a221cc12a8257259622b22dfc5bf081e21a431d45bf8c7622f460085cf118e1dd44618c2527f621f43fd948d083610642df88c0984b094c07182cf859e30924b7c417083225bc18c89568eeb0eec3ba9208984b3a1c1668e8a8eeb094c7d187330ee9231e499936f0d720ccc7c345bf8632231a1bcc5bf078e0de260cc35106f1300643992090e5a1c8c7c78fa3115a24240dd4bfd9fbe3e3c36f8fcc977f17a47dd4b7d8b9e498a4ead389086925e61fb937f26f125be20d8417121d23ee10487f28633095412b842d063114ce2e7938e87630ec429988d887630ec447d89788fc740d412a82531e7640bc7ff8f0300c60e4c1b78039243a1f8c82a872320a5223e4b783370666223a4b7c89f066a24f20ddc1bb12dd270e49e88c3077224ea4b7c96f13160eec46848ad915a24b41998958915b0ca4196893c90e7096412988ad07a221cc1c290db241125d64ba89c317fa3cd24e1c39b180240aa4bad03318023ce24aac4030d7214249aa49458b9e52024a0c5e928c521ce4568427124a253c45e8985042222b42128423082a100c4cc896906a2160c15b8872917b10cc4ea48ad915a0f6422048ad929e1ae44564319821e0c62456c07d21de481c20584070c7a0954008825704a6007c9048449115a1cb46e880ef02863e1c7cd8f5d1ee63f8418c8ec306e20be44aa48ad8c7a37441298e991f3611247ae8c790e5a24cc1b88fe0912f095c12c8409288a50fc1f745338a66232a384c5db183114ce0c188bc88671e1c0088023086622b40d588150f0e10cc29988971105152e2ee92cc88671e1c3178011004619040d288ad0e1210cc4a0854b12f125064a0817d11f705e447d49419dea1be44e148ad8a664b3c45b48a784aa0064011825903c24e5c0f248978bba004401187870982167c0d5843b0822165444b89331282265c4a248978d72205444b88a7193622b2299c12506d613043c380110032169c39980af24690dae1b585ef0bba4a2c10987870022008c3209289035614cc21d83d90b910dae092836b11fa008c3c38011034a10cc5be89c286d7008c3c38011034a18dc31780190c82167c2ca85a70e1210cc24180af08de270c1d8836b1dea1be44ba4b7d87623bc2219c7870866236256dc5db09d128d67b28fa30adf0dbc2b749fd8f3a42d49e39290936f0ed432b496384aa094c0038f8f1efa3d9c7a7872d0e4e3e2c6cc8f8c9213095412c921a91fb17bc94448ef8d722412474c6b911d11f8605392068f0f16a426047218b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20745f68fe7092a03f62778fca819b00f417c9283016603f43d940c989de3f9a033c25b00ce0c8c13d82aa80cf032422f868300ce03347d7803d090e3f2c7eb8fa102921f0489a90210e623faa0a4c81d19063f9c27b8ec8819b117c34180671a120994092814b1f963f5c33384b51fd63bdc01c81490f661edc85e877f050a320c91982f705ea3b240a18e9d0596033410e821f1f420e443f6887d0dba1d1a132c45f0cba0324242804508de14d47eb90150cce12d478d8fa11fd63bdc01c816303de337a130c4f71fcd032622f868300ce0c8c12d84611c8609847e5814b097e03247d784d109a63f8c1758e9d059e098c50a87b3217a0cbc14240c988be1184721847104ca0322230c02f09723f2c2308e9d0266480a25cc02f0272480a230c4d31f5e1d443ff8c7688bf0c8c12d827b0559098613086df1fb9098622f8e9d0ea21ecc3ff8c771f5e12e426f8fe30ca6153c1668fa10072098477b8371204e3faa22fc6df1fba3fbc39687511fd61ecc812414b8d0605440a58e9d1d920b2c01a87c284cb099477b845f1fd61cc47eb42658d06019c23087c1101a48cc132918881933efc0648f1a8f8b15cc7eb47599dee118442647558c663bda387c52922751c1639b949b0e791bb623784cf0a7e17220f2c00f001607920dfc163072e07bc0df46eb88060ccca1187468cfb106ca4688652915195e1a392b28c43527485b45c7923a30722e1c3f70f3116fe1fc87a9215e42d43f8883927f610dc36e860085b3000c16c45bd8bc62cc22bec3f3112115d62039372897b124c3ac428188520a02138c32904e112a60078c1288eb108c8a34457891a11d21f2c3d9106d0f3635d8d8a87630fec9fa42c985a20b2213ec24d04f90ea69ae8e4687370f1c1e6439986524f9a1c9c32927d90d5e1fe90d2860710a43824301881e272217dc3e526110b7616e944885030d045e342718806459211ec03524ed059e28b828b1d9a086410b84810cf6009c2369156829b145c79641318a4e163c60540c58eaa17fa011c16700460314204832304ae094c17380ed0646095c129840905ce02f4a2286b30c8a23b44bf832f11110316011816704ae094c19180c5288a0bac85384110262053446c889e829b0c8c11e4131930a0c8c098832b01ca037447f8253116209c4140413181ba23fc1298130818b008c0b380c5029a0cb446c8892829b0c8c4bf840d130a0cb4191897f081a094c12b81db01ba23fc098c96504e204c44ab40c58d66059c0a686b30046059c12b825306460b9c208840d11ea25c42eb88a310f61dac64988d3064623643f0889e8047008c06289ac847b094c0ddc0e505d5053605e80ed0c8a23d2062c2f302ce095412b8253064616f444b84090b86220400282e7090a137c27d825504a603143da8d17097a34e2062cd23097a3672011c16705f60534062825704a60c8c2eb80230d66228c43d876b12ba02f4173840d130a324c1d4402384ae086c21780dd0022008c12982eb214e02f40d2898512ba1e9443e90c50de61d348e5414d84ae094c19188ff08224a32062c25704a60c8c0ed88ff0646094c1fb80c5047a0fdc12982570632195c0a6890e818b0c8c129825703b60c6421782550022006401182592412481c0558005018a06ec0d28a45121246c41d88143014a1c8c0f085750aae149c175857d0b8d031620680c485f7059c17d83230fc10bee85282df917a23fc1298323115a2614138833711620a06098889a84e30fdc4db423da69629e43f941db88220a020b3c32310e6258a0a6c429178d028e20c842f05e60cb40b380a31736095c6898d1104b20fbc7c782531eca10bc31b862f0c820d344dc84110866261447f81db05bd028e6888d130c7a18dc12b825902ce0fbc95682551ef618f43178019003e0bec1818f8f1d96048c0a68fcd0d9e028c7f24167935a09547bd8271061e0c0c765830105f6343c20a83f91ede1fc43f990af0fce42d40b38f1d046608f4492416787f209c412a8f7b0cfa094c7b280630732059c91987c10f8a44d440f83931fde12a41b383570c421bac981826087271bb4387430f9f460c3c7f782551ef60e541c9842912d10e4e1878fef0736255a187c2551ef618dc320830f071e1c7c1c9845727210e4e25489ac861f26b418783930e36255a1c9c2551ef610a41cd8fef08ae3c742548393133112a613886c1082a0f44a4b8fdf153a1b4c3668db1095223fa22bc5751fb10e6e12a870b0b7e10a44cc430f84aa3dec31b8019004619044b4842d085207a438f8f1d1fde0e6c4ca890f036a157c4688fd928ee3f02138c2711fd2094c1388f5f04aa0f4412b830f084e109421e887305ce25fc16394451a76137c26c8ec51f5a3f2422b84bd0a1a224a187c27107a21d34219825304b20e143978fd284e30f4412c825313220c3c3a6843304e213024c8c63d0c6e46624bfc25704a60394173430f8c7a18dc18782531eca0f4431b801104ae00644bf82c705ce511426f80e509b23ec47e684bd090a12542438e451fb23f04a3b80ae92ff094c7b28f8f0c7a18bc35f88731fca0b344b1c03b127924ee01a8c9f22a9246647a89710022008c8ba88d29217496c27f412b87ee106c2f4885b086e04ac7f94897884a0cec44b48f187ee402a470c3f30fc9236619b832f12b1232e23d8bfa918710644b443758a7e) (ReplayFast.packedGroup 6 0xa647b18fa1007a52b442e8758807b3c6c032814b1fba00ac65e8fae807300e47c6814b1fba052401c8f8d029604e201cc285005f00bc7b182a31f1a00e47df803d20463b2201ec14b1fba00bc7b182a304c23e3201cc02f1ec60a8c7c6814b043a3f72017c14b1fba00bc426802b10163eba017d10f005d00d67bc8fe708b64062017c02b18ee3eba016c5ab041900ae0158e43005a3f7401782a11ef100be0168fdd0056390c15482a71f1a00f47b1402d806a00ac0338e42805700b40158fdd096a3f5a015c02b1ef2015c7df8035090a01fc01c8fcb005e01cc03b8fa11d9204bc78d845722de25da01cc4cf09a600d4259846500563de403f802d009e00bc00b8077041621ac0d3402b8cee00d4242802d1f4200ac1858f8d1ec6016c02c8e9d05b6300c7f58eaf10964564242918b00723efa02dc677006a1214016876f0eee42f44288e851d5e3c6c7f5816918064294340405980b2121423b8fcb09663f5a017c02f1f1a00ae02b8fbf0cea00d424280cd1d3a00ac0999170805f015c7df867504aa00d4242802d1a16016c7f38691061a0a5c7b1802f1fae12cc7e5808f1d92023409281351d3a18cc1218295208d0236017934880b73f5c01a84b303d9015e01a803989423f5a01ac02d009e409c7f586491f4200d472180391ec600bc8109135109a015c95c8fe30d9a3f9c04691bf0db2016a046c4910932016e07e8fbe80af00b42a48fd6807300b4813869b22c2152439c40359fae00d4016804f0a920a7495c80b11f1900d601690271fd63e843248f7900ae15248b08f63006a3a4c1858f1b1c8607ec01c4035805a015c2a491611ec63de47d090271fd600d47218491005e3efc810808d0f663c6c85e8e84806b3de401680570a923e8410080391e363a143e09135006900e6027846f0c5e05a40358039004d00d6016805704023de42a491611ec600f47c6804f25723f8c7d090271fd6098c01a8e9d015e134c16740578d3600b48138738806b0a8c0a78f631d3a00d48104039809e32ec88a402d80723efc02d80571e3609947d0802d1f1a052c7ee8ef7053e3fac9058c7f050a390a14fc05b00723efc7d08fd702963f7477b86670a8e390c8b0849105fa30f47b1405b80723efc7d08fd702963f7477b8485096e390c02d82cc80af015c132cfd702963f7432686491ec609947f5405780723efc7d08fd702963f7477b829f1ec644c43dd877700ae3fac3338e4309220bf202bcfa102963f7477b829f1ec644c489a884d00723efc02b8fd7005a3e349058eaf1c861234022901502a63f2a14fc0391f7e3e840168f8d02963f7477b920b0546390a01ccfa11fae00b47c6814b1fba3bdc6858d0d094200e47b1829722c23de42a3853f1fd631fc78d94850d1e44ec7f384ed03db1b4c7e540399fae12847d0802d1f1a052c7ee8ef70072390c02286671fd607b478d8c7f050b0a747bc41eda02a52140a9868f1f9604b63698fe68073015c7d0814b1fba04b47bc8039061504b67d08ef700fe052c7ee91310f761ddc7eb84a11a16343462d925518a23c6c2b38623188e04b409784ef0c3d015e7d08fd7005a3e340a58fdd1dee19d433b86711f7e3de47f384a1052e316c628829d061a3d8c78d855d1c86444c898805703da058c1c787628073052c7ee8059092212647df8fcb09a23f8c01c82d109a63a7201cc14b1fba3bdc01c827b053e1ecc85e828509de13c422d42cf80de3f2c2468fbe859b48c417e42658a8e4582016c02d1d92052c7ee82618dbe3f2c36a8260825b12642788fca805b00b47b1814b1fba04b40668e9c825b193409640cd89be02c636d8fe2805b052c7ee8ef7019a00cc0168e9d1c860a647bc92290f8e204c0588fbf08ae134c7e540cd819a390c14c80cd1c86052c7ee8f7924521f043e3877d102602c47df84571f9613442698fe31d3a04a40598bf28163052c7ee866b1a1634340fe868f016103360a58fdd1dee033413282cd1f7e127c0a442cd84ca121493f876f22b201549164265a4fe1dbc8ac8beb1ef2342c6869161047a3efc36d84571fc613447e5423d85163142047c48f011d052e7eb87331fdd03360f98fa080cf12dc7eb403d9a1634340338fbf019a390c01e8faf096209947ee41498dbe3f2a09ccfdd020313bc058c6d51fcd00f601e80b11f9500f601e8ec900ce3efc36b84fb1fcd02c601e8ec900ce13c47df403d819a390c09c8e9d007e017c17c803d00ce3efc03781491f961b7c7ee814b047a0ef43d98781020202c436e8fe31fde008c32d872d17ce0d8c013423d858e0b349ab8fe282973f2c36b8fe6829304e474e805f00ce3efc2778fe7103a1f0489a854f09b23f8a09cc659025b0b2c09480b3127503360338fbf005e052c7d782651fba1a2409c84951fae3f2c42784f11e363b240a4812d019a3a7209cc14b1f5e1964017805900ce3efc11e8e9d02923b242788fcb02722fda0a4c12d029109960338fbf043b1b5436f80fd1fcd052e02c80671f7e052c7ee821d103a48a47f3821f89f63b2210ec02f0f8244d48f9854f1d3a137c7f1414b80ce3efc251865d0d1201640a58ec909e213ec7e58fe7027220747eb87c7113a52143bb8ef7188e3c6a0a5cfd700ce3efc2518689005e521478d8ca71f4105260338fbf0cb205242a78fe309b22fdc7e5414980b21ecc3dd90bd0eee)) (q (ReplayFast.packedGroup 6 0x11540bd868718650bd62f5821108aa114c62182f4812b02ac04a42f780de008a17ac82f059d0b7e359865485b7169c26042d78152055a168c0ad04150b3e22a8451036a158a166c407230d0b1e1ac8ddf011a407214fc6f3216a2df214ccbe315f24fc45db42958a2a45f2149c40526a90a16632866d10f616cc3f78b9c84cb01d48514263a8ae4d82130c0cf1d4202ea12cc3391489095e2f8812f0ac909562f48b3a82d717dc2f180c902d60f841ec8565002610ea0b5c21302d61722129c7b9186508a628a84fe843f18fc43c421d8bde145427e42018402087452d8183152908760bc817d15d508065698a8102f62eaa003c0070b8d059e003816683ff001c3194099800e02620fdc007052507ce0038c1683db001c44341df800e1a9a0d3c0070f7d033e00380ce82c3001c33d4013800e004a0a9c0070afd052e00383008293001c4ce4139800e263a09ac00712d904ce00386fc825f001c48e412d800e23e208fc00711d5046e00388c48203001c18140fd800e22ea06ec0070f25034600388b2819b001c08f40c9800e198a058c0070235028e0038642811f001c309408d800e15ea045c00726d5022600384aa810f001c1e04067800e0eb201dc00701a1009e003831e8047001c013401f844e08a41e880118b6e1592003c01f0022001a00fc007003e26b2010c521232d004600890a50075007e00890a510e5001e008800710e6019c20480bd288a1acc32288fe800f23fc00f800707ee00441298021086e1fcc53c8011007500860088023058e00ea00fc8f5003e004431e862f04a6008447a8011058e008c4568918804324f435f86b918f2191200fc087004223d404380110fc210cc456801e810f004412980890fc223fc04389a91226227c2e885e91a42143c49e860114f220ea044c0070022095412987e1118e0ab447f80871352227c4c58d212936058401181cb12e9021e008825504a60ab43f0825900760b7c7a78f7d03be3e2c64683711309001e0438011000e022420b896f0c760cdc44d4089802221cc4d64007802221cc0038011135a186c4618319116d021e04389ad002210548794087882a0044163802319b6004447f82c70c6e18bc320825904a6008c53c8f4f19b21fcc4dc84390ade2612033c01104ae094c907887280b7103c434402188664bf406e40118042004428b8347068218bc31e86bf1fca3f3431b86cf2559015e07185e30bee0444318402180220d1c008834100ae0084008862f0c7a1afc02c80dd0e99015e01080110c5e18f435f805911fe24f435c80571145016628b924080af21f43fd80210646015c49e8f6f1259015e317863d0d7e0084201805710fa1fec43c87d1064602f416b92db079210dc4ac40578042256c3a640218696004200fc0dd11ea24f4690889e8033143ca5240118042004400f80190e9a10cc06e88ad11e9007e0088021003226b41298d131a2218dc317864104b223fc051830f137228d44c24019a14a004601088b7069a016402d805705e6004412b8019003e0dac1878d131311015e02d8021069a18bc31e86bf116e0c8c03383f91fca1ae402b40679a5a24f202dc021069a016c49440579292173c287805680b701640088019003e10cc4e3872f09810166010834d116e016406e805a80b3016402dc93d1a4223d202cc32311fe34844a4850f10b6016202bd4a700b101562878fcc80430084204840b080e10fc317863d0d7e094c7f286b911d228d449940218c7a18dc3178055067e008487786cb000a0d1435f85c10b7609540088253003e353428980ef09fa50d425284a3055d008631e862f004233f41a286be80430854010805680b309144824021867e08c402a88b70c7a18dc31786410042016407c8c4d189e43ba02cc05912ca143c2f494a5068a24b202cc63d0c6e1b2c6144057868a23ba02ac6410c5e18f42138637084a008421e88b7068a1afc49280551a5a24b202ac0f91dc21ae44a7403d8b9e303a01cc1f11c7500d629385910be611fc6994031874a0e8c1f7402f82c601743a7402b80ba02cc771402982963f740158faf0052125c72184931f9612247df84ef1fce00c47b182a3005d00c67d0802900563ebc0a58fdd09263f2c2448fbf00723f5c24b8e43006a07fc1008f1b1dee44c43d990bd20123de414e80311f1900d67d08029090a00ac7d7814b1fba124c7e584891f7e00e424b8e4300de3f5c0188f8d053a054c7bc9219015e3bdc00791310f6642f48048f1b0ae613c4872403182963f740158faf0052124c7e5848902023efa017c6d51f1900a60158faf02963f740178e43006200a40a5802b005e00d402a84c51f96390c7ee8057007a04b202bc14b006a00ac0178055098a132c7218fa11f5e3f740438f1b0ae600c47e580891d92022c23b81eb03e63a74453875480ab00d402a84a71fad01560158faf005e390c0a580571fb900f602a821e806b00bc721814b1fba00ac7d7803d006a015ea208fbe807b00ac7d7802f1c8600c40a58fdd005300a43b84035806a3f2c0158faf005e390c018814b1fba022476484fb025900d67d0802b1f5e00bc721814b1fba00f44258851070242f47df8777010e3c6c27784f11d92015401a87c518a100f60158faf02963f7432591bf0d3a3efc01cc14b1fba19c4064402f82963f7401c8fbf0cea00bc7bc802b1f5e) (ReplayFast.packedGroup 6 0x2f942bd85670eb617a4526801916dd159e526857b0b9e51cc2b3850f0812429419d8601155e15fe42a883a8af729342b7c56f167d0d8687682e70c6a0d8416c45798bd21b8400c8b4a8adf1b845cb456780322c1223ac61128ca11d22b1c5dd1c4e10ec02382578856095c05b91e080234d6486592eb032a16e406a811f00220f6c0b7812c8aa7103413383590ee9153e3a587088a97505c43d454984ce29e22a3c0d7023d14e602e80fb08a71e7422944f7883613b62e7948a896b0c947b74453804a10142eb936d0446058c01990168783008c1d380ba8607175c3cd8871115e228a17cc33b1fe908ae3a59292804b009417c89af07ee08ac1e084b5138a0c0c4718453238650544b588b9065a106421b84bf8ff212ae3f7884688ab0fdc864422b8456249a17cc2f90456249c6208453895600941e085d1041e11542298ed889731e7485a84b792ba4db48628747017a05c437986b307150be625a802511c60be44e244b5878200942e8845508a6083c76c822b124e12ac10a828b000a12c628982fc895f1c1c9d244ab8782179c4e744a78e0e208a251c7170e26009a181c303004912762fb81110a2e140a23bc71b0c21118637992bc88bf0fdc0de85eb1141116e2c982da88af0cb460742db8bbe0b6a227c47b0a264d3208dc187023510fe2f1851f042617cc62285bd0b92041c086852f0045054e21385f502a6182a117c41101c208ba123c5f50112091a112c22527f510f62898da68867149c62293af03fe44421ecc48101d3035c074802287971204a2f438d8d721baa1c0c5e70031098628f91108213205407185e327a2061c08442298816109c41085f7040b05ac85c41f38d6600f201fc0b7040a453c01f8022835f17d429385e1042642e41f085c882d7045c0b5415383fe1592012c025139e06bc4eb890103e622e40a98057124d07ce11487cd130e164429381af13ae07cc4d78153124e4d0c4cd83b5034507ce11589270bea07ca115c1af02a6275a114c5e3035e275c2e7844f08aa271411586f9130e08a443b8829184108ae4e281af13ae173c22784550a7220a443b8229835e275c2c190a512a1065e14581670432085c672810d0451054e2f48196804b24040a985e3004a301c07190cb102a4f440c38109078205c421e822a821308b41e88109047e071c130811e8213042408180228457115448d866d121900960a983c10bce00940cbc21108650096012912518a60f042f3838d032e245448383f90701065e0cb822a871b065c446822b84564f441ec4025804a22a4791838d113100961e085e7087e009448d8f23214a4f444bd894307fe0e0422889a28703173c22a845306623b641e58798804b0f0421f85e7214a3c8c9e88025071a25cc228890c804b173c22a845328e20e0476c8845126a0f2c3fd802488a3109c068443f878210f610885e70867114c22a85cf1db1100e62983ac87b34c1c1e980d7227a047c01183d10b4a453c11f438d8ba60e020a9c15311c50dae17a842b0bc208fc0e880cf04c20ef217ac1092651054e1ec81b502a6239c0db88f3085649f20a9c55d0782179c1ec82f5036a06dc0a98403089e115422985cf07f23b641b5838d19c633cc0f7854918f9100e0d88915131a10ac79443ef87de44ea1b5c45508a603141e58ed882a7102c0da81b102a610ec2f0836b1235054e0d881b502a6102c0d08047123608b4213801082a706c40da840b036e179c0a9926f123624442f0919b220e035c011947108aa114441c882d0ac21c2c98b41538362100c0a98eff1235100e0d8801700ea01cc20181ab0f7a264a201c44f08a23e942a48fb487b30f641e043ef8a5603221ecc5cf08a211542f385630ece20f42ff43c1835e275a1dec06723210eb63a6841c861f042418741f38816109c0f9439180de51642c4438d835e113c2288cf319d20e34671436b884e004493942f585ea249c0d789d70bce174c22a845107020dac60a89870e1620e44168563036206dc2a2899a871b12842d6436b88aa11442b0910d182906be384874b035e26ba18fc59f09810c66a1385c8861f040c033881485b73fc42938219042e0b6c0e6848125450b6e043802308da154a114c46d004506be114872104520b6c471830f0bb6148498889cf035e249a187c5f10a420c3c1c88900861f167c25742db88aa0b6c40a886902e2103c466830f0b3e19b446d430f85b61774092830e85b7152c2ee851b26220b6c4de8869035e0f445cd891a85b7015c2ee851b262221a420785d305b606bc1c0890c85b7247c30b897c859f174c607422989821e1c471836b05b608a448b81af0b2a26d2114c8b9066e17bc3c382db0a1a021418f8319103602f43c7886d01e214548978229059e38e21b5c8b90f0e130416d838d0bb608542f780050b9207b419b82db0b3e0dac28683ad117e23241fb841911f610da1b5c36b13650eb628a85db010a0c6405e912f183645e471c4391860627121c6c5db042a17bc60e8121185208a4364945d0af200142e44381889e115463286f922cd0dae47b830311a90d8e3fd8d9a863f113c228808509390c66042844f08a2050424e88170f150c3e1c68884859f011403780ae835f17ac16781af28cd0c360c3812c86170ee44bc4303889e11542ea817b0d0e4de2180c35925010bf66d386b30c8e444217cc5d7089e))) (q (q (ReplayFast.packedGroup 6 0x5f4534405580aa164434144cf800a3444145449193f64fc4518447993ee290c9f88a2a80ab01542cd868287670ecc23c8489101d11e67db84971c6d0ece7d28fab092238d2154c0c9078106fe10b939a825316e42c284eb0a5a198a093c50f1f8501961da83b280ab42942fc81a9024e01942fc874d0a260152032d0a5035217e403281278cee1d3477c4065800a42940d485f90be61574341874d0a1e3f3477c8d1104020aa478e81271f8201947f7872b0ad23f7c2e48489099e3ec2032c06508f220443ca81bf1f45049e68880050aba15b42b884ef09e2135c0148fe91d963a7c33c8129024e3e3c722829d1f4647447bd42a99a2200142b9856b1f8213542678fb10912122c7ef8e45202a0aa49f546838bf21d347ec467b835219ea340c9ef14024fc4504467b8cee3bc21e0c3c101b2008a33bc84313f227a40bc8a2c8ce319c48a5467585da0bac02683a68ce717a4a0e46718426178c076888a8cdb0ed4062466786461acc379895e8b7316e47fd46638d7a1aec013465d983e180a1bdc00306f5196e73884bd106641aa32cc285151a0ed4542465398ca2a6a327c0c90a5e489ca2f463f88fe1c5c2c3428587720eec5d0417d82fa0a1231dc28b1aa20012319c5270266128c23594948c6314b43784627839e4002190c33904ce025c190461f8e36073c980456f87e6240a073c1cd0add035606a80e68c2f31942879118816317d421690b90aca074c05846138cfe18022d8c1cd2555167624085868af301bc2c3456f838a008a2abc1c5030e081a2a3c5990046026497f436d876e306208dc1cb0236497213ec5e90eda250212fc3cd004d039e073802284bb097412f859c84ef0d7c011402f88524b8a008c02f149a004413b833516dd09de13e8011149a09dc197875b172909de13e8a4d0a8e09f40088a4d04ee1024191929c85770fe49e3934a84fb0044526833717ad088e1fe8222825704ac45241198d6647ba008c011005f1e1c0174011802210bc15d4011949a0eb415d83f9149a173c00894730ca61f92008c2450b620aec52683f9002218cc21b87f3216a0db41fc8633086e1fcc3ce90a5023225740958b3e80234e3415d8a4d0b9e00bc00886130fe21fcc3fb85f70fbe1e7485a876921862df49fd9483214a2bdc4ae936d017e030c5e4827d172d0e7e208940480230aec01785f70022430c57b826729060a1a1b6c5830af22c1213ec64f0a1e1ad44e58bb506da0ed40ba86f50aae09f41cf45578c7e1b1433986e482df1cbc106412da3822122074c0e92211047e06a85b9025a047c0b742bb8aae0aec5f28a4d0a8e0914307850f0add16de3e586268adf173ca39860110761e742b78d3716dd167632186268adf006455f45478b9e1094204833b253a21d4a398af710aa20ec3bc42bb97aa173c2ab8a4d0a1e091459685e9003218045af883b0f3a4294572895d017e030c2e785e90c0220ec5af82f305762e949e392788577173c2f48601107642d486286f30f3a4db40b882930d6a10144228b5f042226942068c35257a0d3c5dc841f08c6528c3f6805d02c6190c15d42c78f3a42b20b5c5f727a2178c0b58efb0a8e18c20e4c40d042a0d640e4842b265a463c0a482c68aaf2f5c2ab82771499155e0178427149a03449e88af70aae4a7420485b68aaf0d142db42778ade2f9208ccacd0dc22aba077c0ef0c3d00be526861b04ee18ec5b783310ca64e643f9879d1a6e2bdc102861b005e09dc31d8b6f149a17bc198865327321fdc3b487f3216a1ae4a45915b0ba61bcc5f0859f02321b04371850d0b3a2f7208cc515043a30a403a811900ce488c2ab846d0c2d09de52682050c3600bc32c82770ca642941fc8337086e1fcc1048af68cb3186c1028a4d07f2429457b865904121fcc86f4659882e2f22329c41b167d18ee122802e8c6f242c614402f8cb2186c102802f172e18cc526865315ee2dbc6cd87f30f9e0cac15b948b0d7221241d885d30c6e18ea017c659149a08140178b4b1a4207b45664659840a186c32c8a4d214a2b3410487f30c25196630d8a4d040a194c01782050c36145452686590d6648fc57b46598c6e2cfa017ca4d0c360814017865391f6366a017c20503da2bda012c025005d00ae012802a8ca30094328427d804a09f2326c0250ead002601280088c9700943b04649804a1d3a313c0250c4d190e012875c8c8300943a9463f804a1c3231ec2bf025d18ee05e8b371b3e2c7231bc3f901f2431a319c41b08322c42317c53f2275188e04292c88c3f256c95c912e8c372f5c2a782048c2f3b4429580cc8ac7103c2b145678bae324a102c567040a16c61d68a4c876342d49fd83b122b510c61fc841908621fcca4586b9056e315c1d8c5b10761184e6cd8b968957160c255887a8bc30eec0d145d58b8e03b48a584eb0a8700142a145c781da35422e0c83b108a4f1c99e4567840a159c526824517ae2e5c25fc4bf1b35152e20c8248840b2f942b38a9f149a152c10290a50a1e2bdc4a98bb4840b29342138b6f0b82102c00c85e5104208122e0cd2115ed152e28784270b8221d42a5834516dd152e2a5858281bb4d7c06e45c195ee16dc30185bda36620ea2dbcd2116dd159e52685670b6e0eb22ddc5e9003116de2e78a4d28e62cfc2d6856717ad16b620d857b87f21f9209bc8a5025604a409b941e8acf) (ReplayFast.packedGroup 6 0x7bc98d46bfa16a160a35dc8310b051a3634686028d5715548f446a785120aba350c429230d199620882bd01c21992344c2bd03b506860d0818f0d0f0414085802286c310a41098411057a038419e83610f2d09de082810b04ed1a164908ab88d03248455b40ab8156057a33dcb3b16420db45934673881219a61a492d08c930d2c9684643880e07e231fc09302b9182e04f81588c0f0d2c854458f81e24e1a0f7c1ef100502be2cb80ae8867163c219445f883e117a186c1930619162e933900c86f30eec1bc43b3866e0eca094c6dd02510df610993f686f70df41bd4587881a4b1a166c423059915e639f870e8ab7106c32444a580aa00421c8c4a50721096615e825889af10a469441fb885207ea26ac4051811131e20d88a08947106c98d41df881a077a23cc41908362c52036c5cf00d9116e0bc9200888721143fd869480131e4400443df810a19721e6c32303f10efe01d90e6815f02bc38b88ca87670cbc19a8b46874f42e41ee80ba85d30ffc8e6406d87f2031202ac0550eb601b2163c83b03f342d40fc42ada92628e20fcd2a9058d026e3a08ff080db1a2402a834508124b4403681f900aa0d142cb809b015a0ab49ec406d80aa4f5c03690a50b9e07e41748069000a03c402a8345081211041ee83df082a109c823828b21ce11e434082ed8a1219ca174c1f9214a001402a834500da102422083dd07be109c221828b05d201cc8898679223633e495c83b308f10ba602a834505d907e662281f8855b444c1a284090cf2165c22084c9098e0f7462a41f980aa0d1420492d1055a444c0028055068a102422090a507be4c64174826703f10ba6036828b09210ab60028055068a01b420485f3088242941ee83df05160ab41338490855b0ab417382e909b209f428142ed85560ac4133872700da1ccc33d8c97256d07e60fc8d14815f11ec766847b0be647e405792210b390b6e1d382e684fb1aac34286ca83f30b0479340f5877e07e2079c0f501e6190a134c1f11e85079e8f79494834f17cc22d40af88f644b2036c68900aa1d6c852805500da166c2cb81a70ab61024220841507ba0f6c96885910b9e1ccc3978c8d03ce4c7c22180af00de17cc27f85070d4e1a1c13e84ea83cf06a42e782b30562458488983b3166a2a5c100931b1dd207c470a41a780aa109c204855b088103ae0398069056101b602a875b00d903660f38e3a80db01b48528055068a1a9407580ad0562311403980d908f600d45fc912881d701541a2806d081209a4968809b80aa0b6c04d8409068a03ac1a286a50d7e0ab413584090be611ec3508c0b0c7e4fe4251852f0582198c0d342db88120d1407586a5056201cc96886be84d331140364127a15e20e443f40eb88824b442138b3c811309a4821406d80aa1d6c02a8345000a1024044806d00d203ac620917b2236411c2f982db0cca439c17386bb054e128c33484f1024d03ae1a28409253a4c7a036c08900da028404b83c101d61c9c64b40eb80da02240508097078201541a280eb000a17cc0df84d7284109a609490910daa425a094c6d10db6424a075c08900da028404b83c10a5e085c02a8345000a372c79784d5208901b60448055068a1024036872d0e4e1a7c153812901d615e2094c2eb05ce198c1f1863080db022402a8345214a04a407580af002e01bc036806b0c160ab413381a5238e17cc27f85070b9e1a9a094c34504d2372c79786bb0d7a13442f9863f094604a2134c345081201ac05782690c0d022602a8345000a42942c58089188230aca1485f305b60364396872700e21b3495b40d9988250a4615834519f24ada044c34508121b8c39687270d461a7c37280270cc60b041e693eb05da13ec06c80710112161a372c52d0de20f6c22046e3868a1024158807308824b442138b3d0d7d162e02a83450b151b361338eab21cd1afe88991a10b0d1a9e534827d14fd1a1e3018839215e1a1c2f48fbb16e605f45bf46878d0e2c3a34ecf01206207bc79b459da6821b2a038d04700e21672348cc2b285206aa332c2ed0cca0b9a344c55b089201522adc34500a9077614881dd0ab51a0e9a780048cd31ce433486828d0f2c2c0be8a608af302bc03585788d074ff439c4679a2261ccc393868b280e161a09bc4710985015602a8137148204dc85286830b36143c301883b0f3a2f4c5748c33152516e65ce910b186509ce2068272899f06fc06641378d06429409b85910b36165c4f689fb1496094c2848a4688cf30cc5254363882e106450e42efa3b2445202ac5f90e9a015438393a5099d04de17785f90b720d8c2e8813707ee0154233874d1a22028c86f8649882e2c9a233c5f90e9a119c3fc87ef0ba204dc27acc3116690bbe2dc83630ba204dc1fb82ef0b0a2c52177c3630ba201543f9879d216a511c85080bd02e2099c27a82ee8b7309141b180550602520c19b828784ce0a1a233c2f3090a113c622847b062e3f043da8f7a86c7211c02a90a50b720d8c9b486490cf2113c23380fc8cf32bbc559850b10a5192655286338a1e214a2dcc8450ff6429412285b886c70d8c42245b99b362b422c2c32b11b915ce20b82488ae319243bd456d8ba21734571412b866e04aa223c591088e164438b86328ad72f4c5d493c315d115a65e68ae127862e8a277c83b108a1fec15d44918922292a275cb3b1642)) (q (ReplayFast.packedGroup 6 0x27b200dcd211496160c42b801a825f0a2c0028513086604c202fc05f025e2de20b2c11124a1017e0e4811500be04bc0e4805715b1017e09781c900be05945428bb3293e2ed20b2c5f70222145c27f85030d1e0fdc10a80c102c9017e2fa83f7025e07240928231042a044428b84ff188a140c23f80050d82017c5a980e50e9e418c27381fd068e0562097c1c9022a07240e0812f00b62b42097c1c103920c2409741d190ae160a097c30b060e10ac08885f70a2e1d3c27f872f0ea6140c3478c5d03a2517436581610d5e139c9618469025d0c1ea41830686171c1c2ef842f042a17e408885f70a2e1d3c27f85790e5e140c9c2868f0e3e16743a6853f0e6d0646767819102da488a184c1c103924ccc10a8111188a520c002828b060f29fc5c1830b17250c0628f82fc849b0d1c30641c1839207040e3c0e50222145c1a3815a838307241268115822217dca0a8c270382071c28b84ff02c2140c08a925a849b072402d81c9049a0d8c561424d87f205962fb81110832049411882150a2e140c360805f065a093202fc5d108320c9415b84b511e21fc43f987d302ca1e748de9447016600cc02f424d8ba210dc47887f30ff21e743f79447017a29dc5ff817b16d618ec5b7405f860e0c24126805e82cb083c0b287e6853f2dac69b8af283930a7c0e48301094a179c25f8a1b0b9e0fe419684190f3112fe5bc83370a1e10647604301853e07241808a0f06c6286a180c29f03920c045a18d21097d0c0620c85cf29162d4a0e4c587094a072418045c3882e164e2e883f70fc90c062f394830b9e0fe43f28301065a289a2c3c42f0a730ecc1a685f9271512fe0b58ac486bb169438393c5253e1cf439b835d27790c062f38798853f0a7c4f6842f053e194453f84190a1e0c04218cec109490fee133840d070632340b886f3246d0c0620c830086c71b4425a430189da29da14fc5cf07f610c450d8301141a12941aa86fd143a20ec14f85448603173c2fc948b0b060d8c43d83010fde1bf410244318b9e106434a948b0ff21fbc37e84a514310fee28784bf07f612941aa8603107642d45be86f3170615145bc43fb897e12ac5a743bfa296020486843998e0e4e7a1b3c5d10b850d562f3841707f2173c1dc80c486a74714023804102a90b261fd842105910c1615882ab0d461ccc9ed42b998061ce212ec59322a104261a5810917b10306a0885790cc5018e21082b70d7208441ff85d721b21914060836710e221e43d487d50fce1f4411991bd060a0ae41aa835304e2018c362825c8727177c8a491ab09c9070e0e193e286cf0ffc85a8748846f106c7b787f10fe642bc11c8539046d04260848bb685ab106c0c0c5d72915055e28b92c30b0e055a084c34705aa0d9c1a083bb064606040848a7d072629d20c0c181169a49d45604181877606041c9c4191ede0e4c3f9418183024ffa1b3c2d506820c8c02b84390fe642d4632879d06ce2b045b485d726da4f7c0b883bf14e90d9e21888c1159d0b56191834706820e62164c2b70d720b541b382c90ea10e667ad83f3086e1fcc85a8c6507321d9c3b483bb07262e446038a7c8ed30fcc7ad84370fe642d4632876708622e623b3c0e304262c1c5b48c0714ea18ec2be8b6c87330fcc7ad84370fe64f543b393c715820e6456747679eb62dc43f18431159d14b62f1852c86d3178c21f42d5a5ce0da49d582d48ec701cc28046419cbe39ba0d2c1e5238903fe00581a4815f1464057405f80be190407f4761814e057a3aec7e90c991d6606980868eaf041499b475598920aca31fc1bf02c10bd621582f5047e18fc0ad4753822208fa0a6c1130be605323a8c32925d118fe0e881608b93145c0af863f02c114b621f8824829b05342e4852d01f91d3e08885f70a2e140c9b384fe800f043c5fa85f7183a145c28181d703a213fc0b0925b133e139423480068e5f10ac08885f7047e145c28181d703a213fc0b0936718711c8623684e48303504c550402b82c60604015443f8be6038c1098517087e222a2ecc34127a5161e0868022816302c40c485868b1b073c952447d8026082a1dfc0a72471042e19e8289279e042c12c43218b4a2012085c10b020a318401140b1867a0af4058402d815200b216bc5190b5611f208ac51905ad02c619083be80cf149c2c685d90be21ff461d81150162019c8c683bc8e270cb41948a6e8e23078c79d463f821a18fa387d381286514f637c853c8d331014388460d84ce439c366860d0d31117e1da845e8ca3194453d833713bd19461968c5886d7058c32841038de60e2a06dc5cf27f5033e0788360811f0bd41b58103011e0ef403383d301b6033c09792ae8e1b1be49db4545881a08542158359257a454c1c2918f04ea0dec04685448dfb179c2ff43b38766287a378c33315f50a16142863d08724efc1988b5a8dd711e437d463d87ea0fcc5a942bf86f22f8209ac35904ce0e0c97a8c8c81c303841a3826721ce1a6415f813501260a3496045458c7a1512372d0b522862df2371cbcf0d4a1cd2137c26f0119190632087828dbb0d2c3d34669881619a236dcb8b165e1b562108c2c86071fc4181939883f7028c1f681de83bb1424301419f8e3610a4109840f03f60d649b4900103ba47fc01381d50202377c0cf8023070a0b0c1bd46d18d7e1fca0f7c3f70ba217a420d85ff018a) (q (ReplayFast.packedGroup 6 0x178c02c80e3257509fe05385c8807b09fc0fc805f007a0d345eb403d965a106419685cf007a2abc478948b0a6605c48d78b04807b2cb4196841900220c2401e427f83f2017c13f8324869b0cb405743078e9a344213fc419065a09fc2f4943a84ff09fc7fb859b069a0c1c34a87f90fde077459a434d8b360cb402a834d1f0909fe19685f90e9a0dac13f819716761a543f98a6928de2aca1b5c0551b590d8e2c18aa2864b0d8c19243078a2e0c1a0cbc707095e149c2c885df0aa2001422e819686c7145c2fc874d1f9a14247ec8597179d09fe9b4840f104a01641b1827f0cc61714002871710c50d8e207852c864b017c0fc8b2f0b9e506c52040fb8ba210842f4931b195617fc02e80fb107642d4192435d85aa08da183c47b01523114261810d020e0c1a192d0d908a50c2e2f9851725e509fe28b85e3087e01649f48682849b0cb41948b0083f3036c5bc413181ca439a06dc0db00be09fc2e78131080e2c542f48f2315a20934339834901ca2e0c0fc841f0f5220ec11c860101e2141c0ad424d8bd2173c2528a270a1e180441c824d215e350c5c14131962a17a41858131169e255486c8b8f10f616ac337880486173c8c56842e18a1e0b8213fc0db00be0c2c5c5847906d609fc1b185e907f210342e780550bf21d341ae832486c70d8c13fcc1104fe2b421b1c4a506c630541ac86e510750dae02f8b1486c7129420d85cf182a09fc98d883b037a42d45638b7d032a46ba192c7e514450c2e1858b8b09ee2d3a185c05f0b9e2c3457d8479291500ae2e8841b0bd220e441d90af0f3a00aa183c46900450bee2b8892e8057427c11c90a10056511a0ccc0a905f631142cc8199020e11f217dc599100909fe20683f90bd2173c2ff91c9079a20ea09ac05d06d6088206dcb7901b6017c53f8b15026a173c2f485ff29262e0c126c83b080e1c6456841358b9e4b7c2f484070bfe524c41d88270262129469f8b93026a2e0a098c5e90599036e06d805f14c229ec20d813114aa04ac4ef824d04fd04c606d805f14c217a453d841b0b9e0fe43f2805b13bd036e02f80db162a04c40f78ad0826317a417d840d0bd22b242e781310e32457217dc5cf0eca0bea126c0e50499036e02f8307162a17a42e785ff107642d45c580db06131acc02c43078bf242941d9938c85f7160c5a341318bd217fc42287fb107642d4a498b7b0262106c1fc80db16fa199c3cc42e1837a118a166ca2700322d3a14fc213025d0a2e07882cd0c221ef438e85772632418c357837284ff13b4535427387ea081619985cd239105de1998ab4826324845a240af8b9e51ea02fc05f015e04c41ce8b8a826302bc5bc8131015e289c114840702ee211c41d8ad103eb0d140fc417782ee211c41d879d265e2d3a0bbc4ab156904c6057805f1715032e1479146815f02bc1ce8130815f032c02f80af27ca2ea2065c0af019628c20b9c5d103e9032e0658131188202bc00885e702d62b64287932316a504c6057805f175103de00c8ab6819702bc10290a5094a08542fb80cb0a262a14518850f065e09fc09885a12081032e2f38005175e1424301883b0f3a28c4197898315b2173c9b682930d6a2a1410785090c0628c441f878d04fe44ec2918273019605dc0b980bf01ee1d7476c427f95b2094c5d94205815e017c5d482e104fe144c102828b065e0ca4507428b853e410213fc0af00be2ea4114827f0bee0a2a170c22904fe17dc191938701e209cc5d78513040a3f0c14fc50f146109ce28483df146108162fc85970b9e081437e883b216a09ca145cbaf0a1228c4042832f0b1e197213fc9e114da348452b42738b062d4a116c50f127d07d6287886682df160c4188c148233173c28782930c021acc41d844d23dd03764ae88a3017a0462057c0af022a02bc0b780af00be290428780dd0ba234845b18055266216f430040dd81ba05be21392f108a2066413f80a102dd03767918ae8815f017c05780dd073a016c57440dd80be02bc06e8a9301ba2ba452081f500aa12ac5b141f59482143c2fc874d0b9e004499886fd003220e441d883d16c620b44138081229634fc0b88bd3246e1494379853b0a8a2ef40db90e113a207d4385848b0dc507268528a7681bb037420380b513f601540b2c4ab1585037621380dd002227ec2fb816515e60e04561850f080e0d1413383fb07c6288417d84e105cd05962fb85e7042a1c1c00c8ac30a1e0cbc1a2895f1dae323436684d907ce150482041538b0627c205ac5e324e6054c11640af816a017c0578141873a2a4a057c0b500be08541ce81110bee145c3a7816509fe418c34786cb0d5e05040608ff904e62f4c237949f015e2f5a0a0c51702ca05042c186b910f619143b580bd18660e4c5e94141873a2d8a098cda705c24442065c0850a16050205ac05f026202d40088bff10761e74065846713d9032e2e88bff10761e7485a858301962ffc41d879d043630cc14f8bd303830d1432140b5826217440088bff10761e7485a8583016a032e0e08a76816b1744098801117fe20ec3ce90b50b0620fc3c685e70bee083c10a840512ba4db43a28747017a00cc0b881730de61acc35a8d51000a44ec2918ed9016a1f64266877b01960e2c197894d16ce192c07b86228383101425b4131842a04bc00dc05500362dac50c8a770a1e094a00dc01b1a42) (ReplayFast.packedGroup 6 0x6c20393c50262101c41d8719158503ce1b2802b003603cc06d41b9a8362862079c42101e62d6a0cfc01913dd04d6a18820281e706f498d402b80563c8c051402b8372067c0dc8ac301e6173c1798365014607ac01581b9026a03cc0dc8a18826b4b745b1402b883610142f482110bfe4c7498d883b0f3a093c0158134837309142268ab3089a03cc12280a314164b7459786bf0fe620ec5ff8b3f04de10fa079c2c315860b0c13f85e90b9e17fc41d8125025603cc00881b90ebe2d8a0dcc5e90bfe20e48578d4316b503ce13f812b0586173c05182f304de2d8c20385e90bfe20ec85a879d114610144ae8c35018602fc1a78b5b0bd217fc41d88390422107c98d8cab049e1f9c0dc80f30d510b0e2dd827e852317a4993427f824a09141b54271a0e60062137c71b0c4d067e1228b0883330cc48e4413197fe305455e4105837a131a057c6f32871028e0578365007a028c19e82bd0261028e0578365007a17e417c8105060e028a082c365007a02bc17c84a50bce06340cc90a50b9e067c082826f150e0b844f2426f8b9e179c2bd85e713c6094e2df8d42833f29944ee8a630b8629420c6c0af06ca00f417c85f90e9a46ec2fc8365007a02bc17c874d0332067c0c6855d036a078c78e419f815e0d9401e82f9033206345978355164d06361b2803d015e0af4252833d026104065598a0b21062c22057c0af062202bc138825318be3c840cf85cf2926063480f840f04260d9401e827f08520d648ff810107ce0e141618023052209bc8a3427f8b9e17a413f86fd173a2f0a13fc839107642bc85a858316ae519c5aa419f86ca00f412980af033e016c13f427184a602bc13892df0bd229dc00c89ec864b107c54643118bd251c441d90b50b0629da138c253062209c405781990b9e30b437e9493078620e441d882d216a160c3a286f3064a30dc5ad4325836a2d6c4118b6b08b211d2188c25325be02bc1b2803d033e09fe2e7949316b617a400c8a38815f0664534819904a609fc790817118be173c207821306ca00f41889473088620ec41390b50b0602bc5828b0106aa4c3c57f86f308520d6426b91ff04de0e12188c19906ca00f40cf8b090b0621ec43e87ef0ff610fc5959073173909fe12992df03320c92129c2530b9e0c440cc8a6904fe29644418a5284ff29dc16a8a9284a70c440cc839928e6094c2e7827f089e2aec55f841b0b7e519a13fc19928e607bc13f8b62889f160c43e87fb12422ba2188c199089e0c44a398a9f14ee297c2c186b9294a2554322887b0a0e2a5c05e87ef2222305454d4311889e29dc1b2803d033229a42f4840712aa2a5c2128310889f101c1298399089e2dbc5618bff0b9e524c41d871916b5113e129844d8bd209fa1ccc2530bd20e6456185cf0b722dac2ef85270b221a648ae439984a60d9401e844d0bd2113c38393a50732065c0b885d1264a0f7a227c5e90b0621c443d90af0fde2efc5ce8bc486230c44220444d8e36135a129c1990b9e094ca398b090b0652944aa887b0a0e1fbc5ce86fd166e2abc17e8b3284a706642e7825306d5110e5ce86fd166d10fe2ad948c820b106c20f8a8681770b0c08280d3017510ce0898c44880304bc0084311988a0c4422743fb8be6133a1f3c3590d42000c1c242478b424e8a0ecd3bb1075074e247908682c3043c216938303b2074c12381612759010e021921287bf10042e88220879b057426c8154858f043c2168215067a0af4206862d01ca36f431a42ad8682182a0ccc365048a00f602f81f9003600f40cc82c7024a4b7c1568a68858f29a416383cd0f3620e460a8a9b094e30dc0b885cf26da506c4ed42c794d2173c16343cda15e35844f642c788424c6c0de8a8c83eb177c086810702c21c840114199803607e40cc803d00be006c2e786fd107642d420382c70b062c2469f81f515650b1e2e786fd10762cec41390b5293e160c5598b09229603b40b8930f0de60d1436640af8b062c0a01ec01b03f2017c01e80af058d0d3635282b2858f0b1c5494349865a3842057c0af058f173c22186fc815f42942e786d50dfa2aa441d8405097100f600d81f900be00f40cc8713007a179c0578a6f04ff173c0a941998b9e1b5201ec5cf049a1bf441d8845216a1fec7b785831601006e02f803d003606642528349167e17a420382710b9e2bdc16385fe8333017c0fc803d00362cfc5b782710b9e101c0cc8af684e34b7c008419988020adc210821121b221c443c887b0fce1f443b5834f04e24cfc11041538d7617fa00dc03d003609fc0a9419795862554577415383f2066400d8f230b9e506c4fd941b116a03ea00dc03d0332006c0fc85cf032e4b7c0928421263606c40a982ad94be0a2e46f80fa82a7173c2f4949308ee2b7c2dc8bc480ab17442e68af2803700f40fc801b025e164467a401b8b9e006c02a84210bd2506c65585ff263603c441d81b1188a42d400281530426178c14582ad13d9066602f8199069909fe7fb834b04fd0e06373858283330e042cd81990a2e2cd41d9c5091f850e06791805506d50dce0ff820a869b00f402f834d25be173c129ca691566094c0cb8b3a84a730cc0bd85b904a61e7c3d285b30a0e20a443e853b0b06228c22e8b090d663fe21b5ca0b15663484584434d80aa0c961928b08825b0adc194812d0b050c962558a0a8613))))) (q (q (q (ReplayFast.packedGroup 6 0x18e031800d001209c2031c00900c62902004c00d001203143198b08818b00240318a18801313dc00440b3815a1d5444a4009818a02cc0048213001a031c097810784aa0062063c0b3001a51cc00c40c58166018c00685cd0bf21d34062850f0662522c1c0855b0d361cea062c16f002102ce0318009042600340158a010166282409780110bce173c19985832916255443c83c9140e1f446ab88488167173c37c8c650dd221ec43e8a030fde1fec60a84b50022187c4ff409982e21812031c009006721a41ea8815030e4f440718c070a2e4b0c0ab8099061100965e993f1175100260198025001203c40068063016617a406380c51426143c08340c582e652944aa85070189031e059800d0012009401980630ba203c408980c7026a0bb45e740b3801a0024012803300c603c4580817301662812031c02b0622018c5a893f116b9018e078817300c6044c51493f11479018e09393f113422e1c1948062824f17a40fc812721a904e628b81f4826b10845c54107a94a2d8a063c517020e04340fa808708ca168c295911c806700940068aa90bd22aec09c800d004a2aa42f48abb001203c40898ac9084209bc11c402582fe009406385e9001203c420d8239215e1fc43d4879d214205c441c812b006600ac50793c30ade285c508825d026905fe06380250bd20024078841b047242bc18140c7801a031c584413597fe0042063c00d0066009401580c7141500ce01280090066044c20d83f70bd203c411c90af0fe210dc3d687d70f521744a0f82bb03f21b5c1e24033804a00240068113049a2c2408985d1001a00ac23c93990fe61e74a2380bd16420d3c2ef81f31871009600480f10056009401985e9083608e485787f10d020fcc21b8333216627c2012c0250bd20024078841b047242bc3f8802b0d020fcc21b8113026900960068aa30012044c01240c585fa28ea004c0c516c605fc0628009030a17a499385e9005628a4a5285070a1228ec9f882fd147906160bf80c5001a00246908a0482ff00340628aa90bd22aec0048139803227d2062c0c5027204ac006802b1612031e09583f70ba2031c8418331181a2fbc3d083c90fa20b4c5908371202504e609c80c5001228640158a310836174449083330fe6216c478879d0a12060ca238163948e355c52541398012003450540c5805603140198139156e0cdc28783f30b9e529a09cc5cf07ea106c2f487e4818b003400485cf13de220c4f840098272031400485d10bd217fc41d90b50f3a00ac2ef82e9101202f49538c388013002457440c5801204e40068aa9160202ce83994a50a120c045944025954a009425a405d801a2c22019c00d156500960ca87f2801304e401281dd0a6a173c2f481eb263a128c2ff805d107621143ce87fb124200241f980c523924284a23832d02fe05d4059892b05f5009609c81dd0b9e14d42f485ff108a1fec41d879d08364c6c0d8931d03d6248400483f3018a15bc8e490a1288e05fc059892f0ef600942ec893880130174015868112624284a23803302c60614059800883bb04e40ee800d15660c0459a41dd8a12180c0ee85d10545077630188450ff620ec3ce85df001a00ac28b82c315664284a2380bd09ca31247ab836f08720ccc5844139827215b4015800d064e17a42ff883b0f3a15aa082c3b5020904e60ee8139060e09ca11bc32d046d0c1e1fb85d1083617a498d85ff036220ec3ce9249044109ce0ee800d060e09ca0eec00d05860d240ee824d069f11e447881831675093612686f083bb003455682a303ba30545558c45155d0d260068ab316764f0c3ce87f3107615bc5ff8b3f164e0d04625432795520c4658b93f116550c1e2e780c48547003441d8195a16a0d8a09cc139001a00ac18381950ada41cc2ff883b0f3a14242d58568832b141c18885e9083606542e883670bfe0c8c41d879d0545065606285cd0a1216ac57540c5883617a41f991c90bfe4c6c062884503620ed43fd81948623003428485ab16690c1e01581390a0e0c1c28485ab17450c1e00682730ba20fdc16185e9239217fc191883b0f3a24dca2342c380562c82139c02b15aa2adc1398aa6854724dc11141398a2e04e20cac1350bb21a1209cc5f90e9a3f32057c5cf0bce1c1405785fa81430064561400d832a04542fb82450a72109c228935d001a028409c427f833611b425d42038a0e057201fc0a7250e0d2c66a8304803f003c0c9803f003d06560b58195040617441618c41048a09fc1518bd28587080c0ca827f17c22dac2f3932685472dac3d18b9284ff065408a8a4a84072bcc0cac195048a4fc402f4195832a080c6208ae88407091402f8af7037b19fc60a4195848a017c0ca83f3085e04544fd8327100e10da0cac41915a105de999801082a722ac5eb4135865a05da098c5e712a903ce08981548057173c07983650056054a079c0f306ca00ac02f8b0881e7028c09891a7026a03cc1b280a302620654207802b01b6108400d85e728364c6c2ff81bd1076211485a87fb096a20545198461128904d610180f386ca028c09881950056036c21094ab017a04d413f812d01e509fe0ca840f0f4e0a8c76941318b9e04c2137c6bf0f51054e00d85e702a504c61b2802b0036179c2ff883b0d7e03cc098820386ca00ac06d801b0bce10841a48b6282630d641b280a30056) (ReplayFast.packedGroup 6 0x368c911845d166a148c06284730b6e3b6200dc05d094a002400d80fb09d5017607d816300ba00ac0518b3b182a20ec42287fb0d2a2cbc79181c11565058e07d8b3b037a2c82096ca0b01f704b402e86e100ba028c45a80fb01a227ea096c163025a17a40ec8b9303b612945cb8b4f264e0a7c56841db82c604b40ec8b930a1e07e42f482cd0b9e0ffca5086010d6620f404081db14fe18840da8ad1087a452c5c781712799076e0fc850f0b9e17a4300883907fe20ec85a87450dea1bcc3ce94a10d6a1adc2ef8967042203542d28ad112ba4db434c80bf02e2148c08c8d1f0b6a11745c780c508e616da0ecc50f03f217a42e686128247086409141a186fa00420b1c6e1025b289c2f48a31034212940048a1913da04b44aa817d02c506862e788b5037a1b5452589ed0012449407d89fa8327105c0c541878b9e143c19b85c10c01047e16a82368237173c2f383f307761bf48a580ed00da20ec4228171078e1f6c85a87fb06ee1d1c21c825b0d660c8c1754015802a002206ad125001103468528008819308bc0d08360802b03440c3830d0192005406a40d1873e03441ed8411044e047c21d40c98bee064c0c3830d01920e9a07ac0f50135007e120811b0396007a099d08327862daa04dc5e70a1617f201ac2150bbe026c01a85270b22111c099855483a301ac0f041cf87a651f20e2c5250a79070e21e8aee83730eec20c806c835b05cc0cf805f150a0b1c015419f80ae08540b9839d0a2e04442fb849d09fe1a3c0de819f14b22a3c0608a6f07261ae4323419f8a2e06f424e85f7022213fc347855d02e6067c60e945d14be0c0454d41a78bbe001a0cfc5e702e629fc20c8a5f031651c20cdc10f06860bd204ac51f012906562f385ff108a1fec37586da831b07e49f88b9282e700241a38173001103762ef80bb0f3a42d442a8a790d3214ac06e8c69227d062e1fe883b1ad221120c2c0a70a2e195a0c1c0e7254905ce07285170ec105be1a381da826b029c2c641318a2e0c22093c5d325b100b62fb802c820f174c3864101883604d205ac40b016903c6086830a81b717a49ee40b3867a199204ec33d0d1102660fc8b76812307ac0c6403d86ca00f200dc365003501761b280da807f0854327402d842a0fba006c4b30dd900260068009005a00fc2588b66801b00ac01f802d001a00242e885a500ba121400281a700222ffc41d8091216a1e742ef8509080a1d1434c86f30a4614a429580dd04fe11742358099019a031407e84710a09024685a879d0bbe2bf4048869906ae03c48024091a78e2bf202ec02d007e169402e851707662d9a004c009005a314c01f8ac280bb11941908d5101221d6201fc02d00ba12c401f85bb005a002404e8c5313f50276004805d0056027202ec03f01660a4402e40f19892037202ec05d01e2291a059c05d007e17a4004802d18a602cc078c03f0bd22552059c01913ed0176004803f0bd200b4006802b0696029c02e83f10b4a018c95f81b102e202cc2e882210f361e74857883b046a18040788202816700b400480a7250e00ac1a5830504f6003402e83d507e20f4401f8c5315de0d2c6298ad90b4a018c0d880a70bd208442c1813110e22bdc85787df0a4e163456f841f06a208ec3f383a101e20adc385815502ba2b4497c87b109e6160201fc02d016612c401f8009005a314c006816e816700fc004802d18a6003459a81d112aa16bc080403f801200ac01f809d86961a94059403f814e00241a59287005a314c006802b0b4a049c03192bf00ba01dc0b883d307a2021c01f82b30e4e1a8c34f87af004e041c8948583013a21eca39876b12aa0f7c55541078d8e1d5a01fd2bf014e049c06380bb007d031e14d82b880bb4bb4943834b014e192418285a500c64afc03b819b031607a489486790c52252a016c02d16d6031c016805d020e05cc0c140c7818e041a0c1c0090b9a00ac0638a0f28360612059c519016505ce2f485cd0c2e2862083c02d020e4fc4561410780562d4a07bc3fd030502660dc8b4e80bb0174016c02d001a0264083402d813200b45254099833e17a407b8173005a00640d680090b5602640ca8a4c8133026445541ad805628c20cfc02d02e603dc0068009141616ac0cf81958aae06520cfc5cd28e608b20cad3d12212035c2a341858c1e07e207bc02d030a065407b93f1030a06542f480a081ef17a4015932701ed0656015802d09210616016800d00562c849f8816f82de067a0c1c5cd030602a20bfc3d9221105ce016800d005605cc25585cd28d62fa20b9c4ab28d62554515416f8bd20daa07bc0f713e5055e1b9820c824f4a1c1a58304815317a40ec85fe805b00240548127005a00ac2cd86dd250e0d2c0538305257e00fc33c82b9056502a60168009005602742cd92870696029c1828063257e07140d68047009a055415981130cf102762cd858d039e1c6c1418bf908464544054809d038649548a6413795b2260c07d412788164bb2063d2df001100b600492df089a031c006812702ae00b40b88b3f11562cea093c00d024d031e2e7800d00562c7458d80c70a4a160c016851f0b5602a4438887702e2082c41688290a7606c422e813713a1055e4678aaa824f51cc4aa40c7963a04c458c409181220b5a031c0a704150026031800916c5031641f8819107220b42b082f10935)) (q (ReplayFast.packedGroup 6 0x92064c0b3001a015c008809b00be17a43d2887d0ca6500403640c3816600340048015016b0cec204857f17fd02ce00c8af302fa06f400a8a5e8137129400a80190ba217fc41d879d216e521c9e18677264e29ca02ac019001a091404d401b87e6006402a85e70036105c336409b93f62b0c0cc8ab280af188402b408f80322ba45208b63011e4c9a048c50f13f5023e006824520e5017e25280150032015485b813313d9015e0e28a9a806f00343ad80088037006456f81c51789006600c801b011e003200cd0a500be006c01b80190122015c5908b530c7a08145d9405f80364b7c01b801901222ea200dc01b006e0064048805f164216ec8528b5280bf00dc00c8091146100de006805f006e023e07180bb10d231a41de403780be084c0978011003200dc1dd81a30b9e046c1c68a1880db05f459d405f803200dc1dd805f214a173c1c68b6a80bf05f400c405da19202441428a3880a7001424081bf01d100de01b860f001900de00c817d03d6084c5e98053177a0edc01b8a4100da173c00c85e70dfa06dc116883d077e2d8a01bc0e3006e14246a88bce806f173c00c800d00ba2f5c3498037165d01762f394a500b9014e00c817d17a607ac109805300be01b6097861a80bf29042e785e7045a01768528b6280a700640be8bd30bc60034071808f019241cc5b1895504c22f3a00cc0d1003229a400dc2450019006606880a3150a006c2f485cf00322a4c20d88e08033006c06885e900a6006453b405381a2028c54283ff0036003415e833b1a8e1acc28794a0807b2f4c0a98ba88037006c0b992df001a2a4c01e8a9f0d2629a420d85cf00a6522c53b4053801a178c109809d0166000c0a6403d803605cc0518a8525be2a4c1f9800d0bce06b4534810508362a342e785bf291635740678a76803703444f64015801205cc252400d8036003410a801515a200f402e8b97025e063201ec00d0036005456885d10bee017c10a800902e6129451385e7038a143c5c9860110761e7411180bd1aa2001489d8119030e11b42288b8a802b017c02b8015144e29fc11485e117150036029803d024a006c02f800d02fa085403684a5002204bc5798d2116d501b6006801b00da109c029803d00be0ffc0be85cf0c421bf4579883b107e42d43c687470d66070c2fb832f1a4a188a036c053007a049400d805f001a05f42e7821500da10042f3862103722ba2029c01b0452003400d805f02fa00f402985e3024a0ffc2e782150bee04bc00885e70dfa06e441d90b500321d1c5b186b30ba9014e0928bd308320cac255850f08622daa01ec03d00a6006c02f800d02fa026c21781eb042a0e74097861b0c4227ea04dc39d149500f6029801b00be003401e801b00be00342e7817d00da006c02f85f7022212743a7851701f613fca08843d0d1e517411f841501362bdc1248bd68137006c02f85e70c42065a036cbd30a962bca029c01b0452014c2e7800d0036017c10a8057025e290400884190236522c50c40538036017c006817d00ae292a01ec5cf13f6152c520400d8036017c10a803d00a6297c9f88a9b0136014c01e8a5f00da02d44f685e7001a02fe9938a76801b179c029803d14be01b405a89ed1526006c02f93f115360ffc2e782150a1e0cbc9aa86010d6620ec3ce90b5278e25749b68745017a05c43798d1f15ea0014235846d068a3e5481885f7001902d60a0801a813704bc54f406d80a6006c02f803d14be4fc454d85df0832062c0368bff153d01b600d805f07fe0d9429384d50b221fcc9a186590869014e00d800927ca05cc00484a50bce006c02f83ff0b9e00f402984190fca05cc00484a513f6062c5ff4053807a006c02f8173001212940de8bd30bbe1694574820f135629042f383ff0b9e143c300935510761ad43ce869912ba4db429181190a56030c05f81750fd611b415487e900a6193201ec01b00be08541ff803d01aa01b404d819f061e06bc54f409b8832173c4f6858506561fe460787ef0d6604bc21e801101362a5a036c229152500f600d805f01a22a6c0de8c65153e21f405a87fb152612d40e4401b80da006c0b9803d164229a42e7817d167603ec59f8621032a4b7c559406d820607e400d817314fe173c1ff806d02722b42036c10303f2006c0b98a7f0bd24b7c0808b8b077601b2096c0fb15ed040e00d8173007a040c096821b024a04dc20285cf027305e4054412d82e6049414541038b9e108400d8173007a040c36a812d15b22bdc0be80fb15e504b62e7821325be01643598139044a04b40978bd68273173c22b8ba8825b173c0be822517a5040e2e7842102e6297c96f805915261acc22b40fb825e085c1f6813902cd03165058a69164242dc0be879d167620ec25884f480bb07e4568862114fd006e02e84a5003604b407d8b3f16120a7c2878ab30ba21a3202ec5e7003604b428780fb00ba2c8401580a3033a34fc2e78ab305261804359883b0f3a42d44ae90c5017a040a02ec0fb003604b4287805d14d218845598603107621143ed90b50ff61bac597840b0b06173c1ff874716121acc076914b02e2063c1a28d4705d619d41f183dd0582096c13580c526262c9a062c28d011a0eaa02ec0fb1246179c00d812d0a1e0354559820f0ba2180441d879d216a521c1118171017e431445186f30dee1bd435a85a50976) (ReplayFast.packedGroup 6 0x7be0c68329032d032e1ac842b042a10342a2918f04ea1bfc04680cb13710786194833301a1008601080ce82232b2c7998b48804317c428d8111184e176c010849d09fe1474347948483bb23ec43741db8e9615d20ecc14302ad0726141829d0b19071619f854f0191070e28a85ef052a4d9c28141c18c52360a091c215024506f60c4836d013106e61a88179079d04a609480890dae1b7c84d4007800e3d6a0d7c0070e8504260038108835b001c14c41a7800e299a0d1c007281d067e00392e4833b001c9f0419b800e371a0ccc007128d065e0038a74832b001c51b4193800e2d320c7c007162506360038a7c8317001c2884189800e2e020c3c00715b905f60038b9e82ef001c5dd4175800e2f2a0b9c007149105ae0038b3882cf001c54c4165800e2f420b1c007172105860038b6c82a7001c5f2414d800e2ac20a0c007164904e60038b1e826f001c5484133800e28ba096c007150504ae0038bb0824f001c5d3411b800e2a2a08cc007154104560038a5c821f001c5ac410b800e2c1a082c00716c1040e0038b688203001c57340f7800e2b5a07ac00715e103ae00389ea81ab001c56740d1800e2e22067c00717bd031639f8741004d030e1fb854d26f102b60928409068a4f9488b861d0eb60f6c1ee80ad04ce515c136838301860624396929b078102b6003875b27ca0d1485280c500fe02b4064832f1efa2d0457c8bb717be03e49e392a08193001c5cc40c5a14a4f9488b875b082a0d140038b99000e0cbc7be8b4115f20a645db80f9278e16943d48c230415030e87390470e5a03aa05fc23d22c102d6053851702b902ce07288408147028c057c00717b1028e0038787176e1e1c08a80af0142028c05440af800e2be4003940f0bae522c057810b16e102be003940f0bae522c09280a901b6274c11b8b988153001c5a040a3800e2f9422f8bca8143001c57c40218bb6008204dc211059102460038bb718ca2f8a047c641011e423424a9078811f12648384083a2261d8c894406d800e28bc51f8a37076a001c5178a37024e292200dc7870035017e2e9948a80bb001c5b8401b8036183c02a4057800e107202ac007075a005201ec007075a28fa00dc787003500de00386c28037006c003802b0d860052015c007176d006e0b58787000e2d040038b99000e00542018007002a03e42f583ff214a00640128c6510e242bc3818bcb08461e9c191801a804b001c5f1401b800e1084108887110fa42bc3e9823b03620e6c3f682b716e1006600383ac802b001c527400d8bd630fa004c517022617cc078863f02b5001e00682450012001c01580a3001a0be42fc8173002a179c3a68d111a26435c00c8a0b165e156c2c94019800e00ac051800d05f217e40b9874d1a22344c86b80090b9e00542f380190ab604ac1298a388033001c051801502e600ac00682f914820b845de40098b9e001c05180150bce05cc006802b05f200644fd8ab30b5a2ba2003c02500360024003800d007a1a4c01b888f176900f60038009003600340128ba9021e145c01e8bb502c2037c156403d82e62a141aa949f1742069c5d94025804a006c0048173000e2a1459085e90b722ecc01b883b17fe03ec5da40378036001c006879d216a25742c188a3017a0b7c5a94025803600240b9800717522a140f78b20803700640038ad880130024003801914622b6469080b516a5002600c8007001a28c456c8ba9025609145904007800e0024006801b0ba2009485b879d107617fc2f2808328e603ec03640258012001c0b9800d14d2067c3498a9e800f17a4003800902e6006401285d107fa03dc05485ff02f220ec54d803d0bbe135454f402594be217c56f40078012003400d85d1004a177c0038173006e00f62e88173001a2ffc0d6883b14d21e7485a84ef0446228c86c8a93017a1acc32a8a76804b006c1fe85d1001205cc0068057004a05e44a980a90a0e01b40cd8981057e00f2003d0b70f3a20ec2ff80fb000d00de07d8a9e800f001ca39402582e62a6c54f80f7130229a200dc009003202cc09683ff0b9e006437e883b216a1d1c2c186b328222b0a004c01b006e002400c805500ba174405a80250022149c2c885df0d3220ec2ff85e9006a031202ec0090032297c56f89fb076e0ffc05085cf00321bf40db883b107a03d485a808115de1d146bf81f680ab006c01b800907fe01542e8805f094a004404785270b22196404d85df0d322fbc3f9805d14ed017e3108bff151a064c549405580320ffc52f8adf15d2173c1aa84a500a9002605780150bce002400c800d15be173c2ff88450ff615bc3ad8ae8806f006c02f80370122174405a80250022149c2c885df26861a64a3480c4816b003405a84a48123017c00c89fb012202862528164812300644fd800d0bce1d6c0504037806e017e00d8091017e017c06184a50022023c999812b0189030e2f38621030e2a4a02fc9ed1482017c3108176817f006c04880af802a2ffc41d85a5278e3e5a048c01913f62ba404885e114bd024600c80150b4a0ffc2fc874d012202ba04dc5d113da15cc51c405f93da07bc50540258bce188405f89ec8037032400c800d092202cc00d80570022026c02f85e90f3a1e9441d887d0c06194c285867b2762239200dc0b3002a030c00d80248193006424880b30192005406185e7030e))) (q (q (ReplayFast.packedGroup 6 0xc0288b85052e02fc06e807b09f2127c250861500290006001866b00a20a6c5c28297017e0374018849f0942121434b81fd000101ee2ed84dd0239000627d820d0252022408080cf000100c6889811101ba000c0288b85017e127c25084850cd61a5c0fe82970536041c08b803109f6045426d812901120404a0c800183161dcc000403180a22e1488981070746467c06e8003017e127c250829700f60a6c01180b9006202dc624837f0e7102de05b82d909d2176c08ec0ab0029045e028866b000605a400980b900620dec9388278822b05b49134111800601445c28465017d03760018051170a02fc24f866b0d2e07f414b80dd1b81041e18a83a5222504067248e4d0da6393a06ec12500a22e1434b807b0cd6000c06e80b7004613740808dd9244e14c427d825e8203037426e807b016e03b40a58c4881ef022436986d9209d03760288b85052e000c335869703fa02fc24f8e1281ab07fc06c403b80760b6a067ce4b03e23cda065c2691cdd023e04784cb0019030e29582f7244102c67c38fc70dbe3f6a043c057250e0052040c0370055019e2648087001900862628203001b033c2a78bcf00ce0084067800d171e0cb47b787f3216a082407d8aef17b604c46328bae80cf00845c78419019e00342f6855d21fa00147b787f30412145457781a10ce22f6c02f8b668043019c20d80210102060457740818426033c00685ed00ce106c010948b000a174c2568bda80cf0084067800d166a0204577806726662f6c06a805e8103003459a842d26562a5c01088c1077250045e0402196ce033c00685ed000a008457785150ce100861228b35004207740674021848a291c5b38b35019e3ccc006859500424ac44724021868e033c7998aef081a07ec3878bc1077202c454b400d801a2bbc010808118be2eba040c0cf001a2bbc04081ed1669020606e8a9717ba02042be8bce8103037454b8bdd036a08c4067800d15de07d45e081e3076e3c32010c0dd152e2f745ed8021132e2eba010cbdd01ba2a5c0068aef17b600845e780cf0102158c0614081881e0fe406785dd178206dc1dc843b02e207dc04087f5277d00865ee80dd152e003457785d3019e1774114874b24e607d459a817117822c8c2f5841f1bca112c1718baf0e161bcc94c8735054a1112006c0dd152e2f740068bcf00422ebc06781db166a1d2c07b9287148d0086067874b0ace1e7c414810711fa2f6a006c0dd17ba008452385d7152e003459a8115175e032c06a8c0d16ce040408840cb952e291c08a8baf000a032c6908b66822b175c19b93de822304442a487f2822300140884101800a175c54b832327be2ebc08087f3022311540658bc082032a5c2eb832327be2ebc206871901aa0a1a006c5d7080a106ca33857d001a30343d48baf171e2d9c19c85488043037454b8bdd02022d9c1a38021166a519c2be87a90a922eba080c0cf0bb6148435c8251114605ec4388bdb215e167ca339197166903de6908b67068a0be42a4922f171d03763c380ce81872cd400283f90836030c06e80f702021a5449084370df604441918b671e66077c569410188361fc43f990af28ce2bb4799886916ca016c1e9867d0d720ccc5d681b107620adc6178b8c81ef106c52d85dd1e6629c4a4585d3259a2a5206ec011152e106c00283f928ce15f485787f1086e0c8c19b90cf21fa077c51540c38836060406180110bd603743d59467036a1ea485792010f3a42d43f8817112ba4314451886f017a1bcc3598a15071628aa06ec1dd13cd030e54b841b03021eac06187a928ce2d942a98bac8187106c3d5818101ba2d940618bac81bb175c1fc879d044205c4108841b049e1eac092818128ce17ac857811f0fe210dc1918b670f3a175c5f880f716ea167c06e40f7843608049b640d5882e2f02068c109038a0d1c62f80d1032603540e382d5031d03ae2ef81ac815b06140568014818b04e411480f681870d1c2a4409983ae0f02043d08103a60814734406d818a0b12032c425068611041ea82808083412c367904c807b176c12540359e82416c0f88e68803f007c114801900d9007e999803d006a01b4020801f042a0914043812f00ca059c07a81af1a420cbc081834501d5021e9f8811506da061a032c18d037a058a01ec041005500d60368041003e0914999803d01ee04b404c817d024e021c20c83b9018600d4095403d803e4ccc020803d022a04dc08d8065006a059a01ed333048a040401e819b0f55040610a810106f204bc07a40eb825e43da043c0990656049a036c1c7003e03ac0208133042a4ccc0ca812f06da05ca020c1c7007f00dc00a401f8b3613042cd801f0142470c06482410396166c103811702920474043941502e24ccc620806d0482072c2cd820b040e010499583e1007e172c0b8822507ee088a112cc410079088e3e48584807b00f40e3c1c7073a02ba0e3c2250832088c0c081c700b9088e050805b0445089612280c8844704241ce8245038e07843a6874f20a2087e35c805c8157147c0554219843e228a107c34721e50836830820d20d21b64833420da0c208343699064841b1b3c8304205891a39da0e9c49903a504c680f81308407080c32d84bd1381080e32d8203092a121c73542039cc2123c83641f982e209420fac40b045507860f08105065a064a0f9c3b70055) (ReplayFast.packedGroup 6 0x108c19183350882102402e40539e16021477340518062049400f8011010202840da85eb033e116a018c037003e07ac114803100a6069c0f18f0b066a0cbc02e8f0d03e603ba00fc01f0152014438d81eb00ce023c05085f3006e06b40758e810a4e164437986aa80cf0064029c0310f4d014600c8037005605d41a883b70366067c108836d07fe009402882ff0fce03240e282b5084a494a028c79b0ace0a7c05040318a9e014401b81250036314c0e280c1084208a403a83230062014c11981b1019a044409f80670f11014e629807080a308a403a8323006201443d6878d272604ea028c0c1038a00dc114834500ea0bcc09283231ac200440298eb700ba026c0154031824a08a403f854f00a2006c02f803100e602f406b81c501b202ac0b48061006e042406081e3071e03e403c40bd80e60494028801b00be07c47cb40738a9e0494028801b00be00c40088229043601cc0da8037018a265c2d08b3a80e7035c1148051024a006c0398061017a0e3c2a7805f006201d401b80f51d4e01e68d681ff258a01e475994031d7503d6a55940b234501ce05e8423071e153c0928051003608a403980d78f4e02f6114854f024a014400d80370056078c0d3805f1e1a02461db817480e31ea4033d0b501210146028859b0b2e00c402f40538452084c753812f0d2101462a785f30bc6429405e8051188a00c40cb806700a613fa033d1090bc617cc26c84d3000a1ae40df817f0251014605e910901ae102c4108ea7214a153c03f80130156065c033805109b2134c28984f10d7204aa033d10901ae3a9c20588210026049411483cb0c1e411a028c40b104244242f1854f00fe049411485c50a5e0fec07480710902019c3938050817b442406b840b104201fc0c140ab9f2e07c478a4075838a03e40544023a2123a9c41080d702d2468c01181cd003501ce0038015006e071406080f908420bcc1918ead046630aca1487ad02121e3405e80ab027a01cc03a81111e12500c78840cd8b320b4202ac0cd026a0152066c1c9084611041e99338816f033405b408d8096057a01fc18f005a062201cc2c1011a493201ac03501ea015c07f80391cad00b60a6814f068a05340a7803f038e005411480a1015a017c04782510d6610ac016414f829a08a4050805d038e348400a403f807e05360e38054807f071c01f82290359023e04780a08297137431f4149868a4a3a05bc0b720ed051628b8014826f515c30341339c6a040471e4131826604c408381011cb104ce82b8e55001a417a098ce5301964162096cf45020e3cfa07acf411e8603fc7154007800e1c24003812d0a42176c1a38131225e306c4ad85950b4e03d487d81c10016120c10e4131800e05140988341038504c600385ef0a42051427f814f025a176c27184a10b2a167c3998eb4825b130400340cd825a033407f8e64825b39b4083906e81bb39147d880dd1f8104ae73c8129a0f603748444127a0fa423c0838e7a81ab050c06a4123a06e41040838e4a819f033c0918fab019a3eda091c10101ee3e92090c96101423e3c2a981e08133154c015408f82f20202000c0670002023a016c5f7042a0f949f5913b005a14ac04c823e823b071c08e8121024606b459d817b1d02094437986b30d7214dc0854123838e07ac07d81a6824306cc0ba411d830e06cc0a640ef8eb60622076d03b207e037472840cf9f663e9c0678fc4816f39d406e90848113071c00a401d803a003c077405f8112017c534812114fe02dc52f80ed0fe6082408c40ed823a1a5454940b780be29a40f681188113017c53481190be242e41f08c3b24b2085428a8503007a070c26087850c720dd202fc11d1526046402f8a77016e3ccc52f8347024a08243f98695011102de08e8a9313da0cdc02f8a7702320fe4a1587f3216a17bc28a820914be084c91f914b01da1acc35e912f27f602dc2e985c7153502260448a7e80bf0474549841b0246017c54d4123863e046208fd30d1836458c0af411d8a9e0462044c5db13da1484072811d02b217bc46b8c1b09fe162428186c90111047608989ec821352aca0581aa8037006c008410585620acc03dcc5100f5040e7ce8e4103e23c6207ac59f0b4e4ae2068c701070e51446fb4007800e0d2c057400781a2001c2e983470832522c02e40d181a2071c1a0818e81a30d1c00385d301a2106ca458341032503460e280ae800f04241a3834b038e001c0b2805b01e9001e1a580af038e0d040038323068e0d2c0848c5f01a2040c0c080a08207071c0928199020a042c561835d0bd603ec0b040f5820603d416a816a822f054c05480c9281a046208ac527244500ee1a3803a801b125c00641118a1a0032083c49500190406249800c81ff123c00640f7891a003206ec48b0019033e244800c819b121c00640cb89320032060c229015102fe1fe81b881730d1c0dd40b7809e150c23740ab8246090a044c34701ca0f5c0604017802e03fa042c061238901ee8b0802080af032c82e405180ae0052018c0850019000600080dd000601445c280bf093e19ac34b81fd052e00c40ae80148063000c0288b85017e17bc2ed84a1093e1852000c0010cd601440018b8501ba0c5c01883130d621a5c03d8026808304a404480f7008101ee06681130a6200f400a4001800200c626f800300a22e1414b80bf0156)) (q (ReplayFast.packedGroup 6 0x1c009805f005e1d3439d8000805f02840078019002a001c03280ad0192017441a825b2609004e009805f001e006400a80070003029c15882b3006e0002009c05f0062006400a8007015a166c00780a7257e16c4009802f0566031c05d91a0805f006400a859b001e001c05392bf00c60acc02680e68027003c00c8015000e029c158400f8026017c01c8019002a4b7c01a802b0142159c3d2887d014205e401d802f0032005408e800f053609ec2b3825121b21e6c35987df0172043c1db841f25dd00ee0508035001e0a6c0168019002a04e40bc82510d661ae405c810a806b00d401cc02f006100d6007829b0032005400384490e5a04da017c019002a001c01791f1005e003c1448019002a001c3a68121007e03840f0402f801e0a24017803503c2006400a80071f1e1ccc7c24035a14a00bc007829b01421d3451a802a805f00bc04387270e5a1ccc00c80150dba028400782a10026001c96880d9039e05c41a991c50352094406a804f0d66079a017c01300bd009e00c8015000e07ec0184013803200540138113004e006400a86a5005e1ccc39885a50026145c0114013803200540038449002601540078c51054202dc076814703c2429436680a2805f003c01382a10032005400381d9006e057a013c019002a001c05a4013801e1a2c0168019002a001c01880130e661cb439392bf00c61a8c0b4807703d244a421290f907a60f543188027008e03f418d4027801e006400a868b00261ccc03180772252001c15080f28027006400a92870061003e00c8015001e027c153809300261a8c0138031081200ec00392df08921d6c10781490e661cb41ee945704fa0b9c0d681510286137c29591eb0aa1009e00c8015007205bc05093d70e9a28d404c4013803200540099287001e006400a80270026027c003802f00860ebc0f0872b209100be0078019002a009c009809f000e00bc0ea871b00a21a1ca04402f804e004c0078019002a029c0168c6303a2085c1af802f08520142017c02d001e006400a802700261a7c35182a70756014c391806700a201b440a8412804f00c404380138032005400992df0e99004e3938019002a001c009874d084642aa009c00f00320054053805f001e0a9c39387330e5a006400a80a7002602840138175023a00bc02e86b905961912017c58b1e3d009e00c8015000e25d4087811b0d7207e434e4013805a01ac0f19127071204540d6400f804e004c00c8015000e0aac007802f05ca03ca017c019002a001c8fd93a90d5a00bc01840278026006400a80070556003c3a686a5004e0b94028402780321d3400a800702be055427884d101b9004e00c8015000e0aac007801323f64ea435692f70032005496f80a1000e0f348fd84490d661a6c39686a50e66009c10c850702be137c0ab812303de035408140278032005400383cd25be00b428b85c902be137c31281570246101c8f8835b032207bc36b838705de015a009c019002a001c155800f05ca2102007c019002a001c1558019002a001c0598019002a001c009927b00261ccc00c8015001e016c00980a10e5600b400c8015000e3e3c7bd8fa3005207841ca84d702ee050416a810e80271a9400c8015001e016c32f80070a2e057c0ae804901a6055c089810d0b9226c40398449080e42a439383dd0e5a1a7c1c380d10322004c01391610d62048c27d803503dd01ce00c8015000e07847c2400f8cbe006400a800704f2003c2e44071800e0572033c38918c6098a02cc02d015200ac06d845a80a71c5490b4043800e30bc13b93d2803700c408c801b01921d34196803e803700b4054801b00320054089828104b20fa402e948b0cfa174c0da8025025e054a018c74d0062006400a80070a2e014c07280430142057c5fe82a7146a1834015404380320054072851700b2452c021836907d6000c0b74043805a006400a8007034e078c0218f470dae1b7c7a58f4904fa0274153935a80a702bc01f833300b901460f0803e808700b400c8015000e069c388403f803200540038f8e8063006400a80a7008600fc00c874d006200540c28007069a0acc628868b0d46145c05b805d0d72014487d84df26b6020a028ce7f213203fc8454043807e006400a8007055500fe00c8031002a001c01f82b100321d3400a85170d4a197c00c8015030a001c0288c4904f202dc132804280a3006400a818503d6001c1b2886103c239448179035209221643959054807f00dc14d8000806f00640a24001800216942d5807a8063166c3a68019002a061401b81e1006100de00c801501e2145c2f98007022610cc00280a702b2052c0934031800e4122016c0190111008ea1e801f800e0114046401b834600b40ce4019803e017c00c80310046006409280a10036166c9528557012e03a2011c01901020d94092802301420064018c0ad1a420172011c40b18a6008a00fc019006e007c0f580310142023c040805100a60cd4197803f00ba019c20481a504a2159c359879f0fba01c405f825b26fa0322038c141183a062201fc05100a60cd4197838f005a00fc3ad810a80cf00c4047808101223ba2029c01f0062014402980a9006e07ac0478ee7005a109c0d28f2880a700c40508d21068a0172028c0370062020404780a1024a007c00881eb046206d40288053038a175c415405180a2) (q (ReplayFast.packedGroup 5 0xe40138037002a001c00480330022002c8b08005009601140f28565085a011c00b91b9055d001601c8027006e00540038009000a002c237802b00660ea42169063008d002600380330022002c00a803900110046399802c80130024022804b0066458415786a7051e13f48db801680134ae4024804c800f009c003803700220054005803922c2010c39987290076002403081e3202a11bc35382af0c56345427e4009805200242af8fb31f6e032c71b80452932003a004cf111e2e03dc7894007800e005401c801f2572014c011800b0082418c004800e801700dc01c801518a20e448b0800b21460aba005c0150072458401b839118a2002ca1e82ae805f00bc021400d809e04b400680cb1e79004e00980070209014e009801f08dd00b6015802c801304340044051805600c4271404f9c5238940808e2c800307b4000404d95b6000200ec01d000100f601e80008093095c0004047843a0002021c709000100fe89780008077182400040398b3e000201bc595000100d62f78000806717c400040318a2a0002017c74b000100b630c80008057176c00040278b520002012c4c10001006e00d806f0049006e00080050982006c89780250286009a004c0010a4200142f785db000e044c0048636804f496c61440258002176c98681430529006e00085210bb6001c2f7801b052a050c052862f023d006e00085ef00de0e44045862e8033006400d8e73020239f200dc00d020e425200cd07f1cc6032c83a401792b6000200ac5a70001004e28d8000801f0a54000c00f0026006400a92df035a006400a80fb0001003e01980ae800300040f5800f085e006a007c0af002e00040f5802d00320054032800f0f3642bc08b400f801e005c00c80150cd2028400980010ace00aa00bc035000207ac0168031034e067c00980010032005402c92df0141004e0078019002a001c07290e707ba42a4009800f0032005400380310e9a03840904013a76a009c007c21f0032005428b80130226001c0ad8019002a145c0038013002e003c7fa8030801f003c00c8015000e01943a68bfc802f006400a80e30a2e001c03e8013022606b400b831d28c2140404a823c802f006400a80e3035a03ec06f802509be13840e08517002602ec089800103d6003c87d802f0cc2030c1238559002e120c06740258032005428b8024805f006400a811300e100960078019002a001c05840138026078401740138026028402e800103d600b400c801521b21ae44388251215e05ec08b80fb004900d601680a8806700040f5801a805f1d3401f400180be000400c80330029004e00c92df002900060078019002a) (ReplayFast.packedGroup 3 0x12803100021ccc0214001800a005401b8027007200240108c51000600340038000800731b48ee917f055e000c01e40018016005401b800500120084628802b00720abc158800305ba000401a803f00a20074a2d8801063100061098015006e0014004802118a20ac419182af000600340138131005e00e401f8051007a000431286b3001e00641d7839714c62a245438325059d003e01b80390e4a12a4377400b802a00dc004803900250026004806f00d2003a004c027000a005401b800900364d1a004c02b000a1392003c13103e204cc71c40058062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31817 : (runProg 6 (evenMask 217) (s31817,get4 s31817 0) p31817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h44 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s31817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7512 u92 92),(R u1 Z3 1)⟩,⟨Z606,Z4771,Z606,Z606⟩,⟨(R u29 Z1508 29),Z5992,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z146,Z3954,(R Z7769 u44 44),Z146⟩,⟨(R Z957 u20 20),Z4981,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z6176 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4187 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1161,Z5211,Z1161,Z1161⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z6334 u16 16) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2982,(R Z7231 u44 44),Z2982,Z2982⟩⟩,⟨⟨Z477,Z4452,Z477,Z477⟩,⟨Z1353,Z5527,Z1353,Z1353⟩,⟨Z2236,(R Z6496 u92 92),Z2236,Z2236⟩,⟨Z3382,(R (R Z7425 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R Z7547 u44 44),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),Z4816,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z6761,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4008,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1025 84),(R (R Z5050 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1846,Z6220,Z1846,Z1846⟩,⟨(R u124 Z2668 124),Z6946,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4232,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1199,(R (R Z5246 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u102 Z2071 102),Z6366,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3079 124),(R Z7309 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z503,Z4525,Z503,Z503⟩,⟨Z1386,(R (R Z5597 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u124 Z2282 124),Z6540,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3455,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7660 u44 44),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z4858 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6086,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z4054,Z255,Z255⟩,⟨(R u93 Z1077 93),Z5097,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,Z6270,Z1865,Z1865⟩,⟨Z2787,(R (R Z7076 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z379 u16 16),Z4342,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1233 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2166,Z6420,Z2166,Z2166⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7363 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,Z4656,Z539,Z539⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5671 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3850,(R Z7707 u92 92),(R u1 Z101 1)⟩,⟨(R Z905 u20 20),Z4923,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1736,Z6132,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z287,(R (R Z4118 u63 63) u127 127),Z287,Z287⟩,⟨Z1137,Z5138,Z1137,Z1137⟩,⟨(R u102 Z1970 102),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7166 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z406,Z4396,Z406,Z406⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2210 u44 44),Z6458,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3327,(R (R Z7408 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z560,Z4738,Z560,Z560⟩,⟨(R u93 Z1492 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6616,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3581,(R (R Z7480 u16 16) u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7517 u92 92),(R u1 Z18 1)⟩,⟨(R Z615 u92 92),Z4777,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1528 93),Z6000,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2467,Z6696,Z2467,Z2467⟩⟩,⟨⟨(R Z164 u20 20),Z3978,(R Z7777 u44 44),(R Z164 u20 20)⟩,⟨(R u84 Z967 84),Z4995,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,Z6188,Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z4198,Z331,Z331⟩,⟨Z1172,(R (R Z5221 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u56 Z2047 56),(R (R Z6341 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2997 u126 126),(R (R Z7294 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,(R (R Z4468 u63 63) u127 127),Z488,Z488⟩,⟨(R Z1357 u92 92),Z5537,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2240,(R Z6504 u92 92),Z2240,Z2240⟩,⟨Z3393,(R (R Z7430 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7560 u64 64),Z35⟩,⟨(R Z719 u80 80),Z4827,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z6054,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6771,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z4023,Z185,Z185⟩,⟨(R u84 Z1034 84),Z5062,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1850,(R (R Z6236 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2688 49),Z6953,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z356,(R (R Z4252 u63 63) u127 127),Z356,Z356⟩,⟨(R u56 Z1205 56),Z5258,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2115 109),Z6378,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3084 124),Z7314,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z508,Z4534,Z508,Z508⟩,⟨(R Z1407 u92 92),(R (R Z5607 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 Z2287 124),Z6548,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3462,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R (R Z7672 u44 44) u64 64),(R u65 Z67 65)⟩,⟨Z830,Z4884,Z830,Z830⟩,⟨(R (R Z1657 u80 80) u92 92),Z6106,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z6821,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z4067,Z268,Z268⟩,⟨Z1101,Z5104,Z1101,Z1101⟩,⟨Z1869,Z6280,Z1869,Z1869⟩,⟨(R u103 Z2832 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z385,Z4350,Z385,Z385⟩,⟨Z1241,Z5421,Z1241,Z1241⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7387 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z544,Z4676,Z544,Z544⟩,⟨(R u29 Z1474 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6588,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3506,(R (R Z7464 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3857,(R Z7723 u92 92),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),(R (R Z4936 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u102 Z1751 102),(R Z6142 u44 44),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2557 113),(R Z6849 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4130,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1143,(R (R Z5147 u63 63) u127 127),Z1143,Z1143⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6313 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u49 Z2895 49),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4418 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,Z5489,Z1311,Z1311⟩,⟨Z2218,(R Z6466 u44 44),Z2218,Z2218⟩,⟨Z3335,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z564,Z4744,Z564,Z564⟩,⟨(R u93 Z1496 93),Z5958,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z6630 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3591,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7522,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4801,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6014,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,(R (R Z6716 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z172,Z3992,Z7803,Z172⟩,⟨Z979,Z5007,Z979,Z979⟩,⟨Z1828,Z6200,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4207,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1184,Z5229,Z1184,Z1184⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z3023 u60 60),(R (R Z7298 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z495,Z4486,Z495,Z495⟩,⟨Z1362,Z5567,Z1362,Z1362⟩,⟨(R u124 Z2271 124),(R Z6516 u92 92),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3417,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R (R Z7636 u44 44) u92 92),(R u1 Z39 1)⟩,⟨Z724,(R (R Z4837 u63 63) u127 127),Z724,Z724⟩,⟨(R Z1627 u16 16),Z6064,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨(R (R u84 Z1040 84) u92 92),Z5068,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1854,Z6248,Z1854,Z1854⟩,⟨(R Z2731 u101 101),(R (R Z7068 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z363,Z4317,Z363,Z363⟩,⟨Z1215,Z5270,Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z6402,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3092 124),Z7320,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z512,(R (R Z4552 u63 63) u127 127),Z512,Z512⟩,⟨(R Z1411 u92 92),Z5633,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),Z6558,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3467,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7681 u64 64),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4904,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6114,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6828 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z4074,Z276,Z276⟩,⟨Z1114,(R (R Z5114 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u102 Z1962 102),(R (R Z6294 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2844 56),(R Z7084 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z392,(R (R Z4367 u63 63) u127 127),Z392,Z392⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z6438,Z2183,Z2183⟩,⟨Z3318,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z550,(R (R Z4692 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1484 93),Z5733,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R Z6598 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3531,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R Z7741 u44 44),(R u65 Z125 65)⟩,⟨(R u84 Z925 84),Z4956,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1765,Z6150,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6857,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,⟨Z1147,Z5173,Z1147,Z1147⟩,⟨(R u103 Z2010 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2942,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1322,(R (R Z5502 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2223,Z6474,Z2223,Z2223⟩,⟨Z3352,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨Z1500,(R (R Z5970 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z6640 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3614,Z7491,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z7533,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4812 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z6028 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),(R Z6753 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z176,Z3999,(R Z7811 u64 64),Z176⟩,⟨(R u84 Z1018 84),Z5037,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,(R Z6208 u44 44),Z1837,Z1837⟩,⟨Z2626,(R (R Z6941 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z342 103),Z4226,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1195,Z5237,Z1195,Z1195⟩,⟨(R u103 Z2063 103),Z6354,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3034 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z499,(R (R Z4510 u63 63) u127 127),Z499,Z499⟩,⟨Z1374,(R (R Z5580 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2277,(R (R Z6530 u64 64) u92 92),Z2277,Z2277⟩,⟨Z3434,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7647,(R u1 Z43 1)⟩,⟨(R Z748 u16 16),(R (R Z4848 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6078,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4047 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),Z5090,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,Z6260,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7072 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z372,Z4321,Z372,Z372⟩,⟨(R u84 Z1228 84),Z5293,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2157 u44 44),Z6412,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7341,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z524,(R (R Z4588 u63 63) u127 127),Z524,Z524⟩,⟨Z1419,Z5657,Z1419,Z1419⟩,⟨(R u109 Z2314 109),Z6570,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3493,(R (R Z7456 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7691 u92 92),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4910,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6124,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6833 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4094,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1128,(R (R Z5126 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u102 Z1966 102),(R (R Z6302 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u56 Z2852 56),Z7089,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z402,Z4378,Z402,Z402⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z6448 u64 64),Z2187,Z2187⟩,⟨Z3323,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z556,(R (R Z4708 u63 63) u127 127),Z556,Z556⟩,⟨(R u93 Z1488 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6606,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3559,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R Z7748 u44 44),(R u65 Z129 65)⟩,⟨Z934,Z4966,Z934,Z934⟩,⟨(R Z1791 u39 39),Z6164,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6864 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,Z4152,Z308,Z308⟩,⟨Z1154,(R (R Z5186 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u103 Z2021 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2965 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z471,Z4442,Z471,Z471⟩,⟨Z1330,(R (R Z5520 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2230,Z6484,Z2230,Z2230⟩,⟨Z3359,(R (R Z7421 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4761,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5980,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩,⟨Z3618,Z7496,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7513 u92 92),(R u1 Z5 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4772,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5994,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6680,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z148,Z3974,Z7770,Z148⟩,⟨(R Z958 u20 20),Z4986,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z6178,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,(R (R Z4188 u63 63) u127 127),Z328,Z328⟩,⟨Z1167,Z5215,Z1167,Z1167⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6336 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u124 Z2986 124),(R Z7237 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z478,(R (R Z4465 u63 63) u127 127),Z478,Z478⟩,⟨(R Z1354 u92 92),(R (R Z5531 u63 63) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2237,(R Z6498 u92 92),Z2237,Z2237⟩,⟨Z3384,(R (R Z7426 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7552,(R u65 Z31 65)⟩,⟨(R Z695 u16 16),Z4819,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),Z6766,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z4010,Z182,Z182⟩,⟨(R u84 Z1027 84),Z5058,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1847,Z6224,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6949,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z347,(R (R Z4249 u63 63) u127 127),Z347,Z347⟩,⟨Z1201,Z5248,Z1201,Z1201⟩,⟨Z2083,Z6368,Z2083,Z2083⟩,⟨(R u124 Z3080 124),Z7310,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z504,Z4527,Z504,Z504⟩,⟨Z1400,Z5598,Z1400,Z1400⟩,⟨Z2283,(R Z6542 u44 44),Z2283,Z2283⟩,⟨Z3456,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7661,(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4861,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u92 92),Z6092,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2521 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z258,Z4062,Z258,Z258⟩,⟨(R u93 Z1082 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z6272,Z1866,Z1866⟩,⟨(R u56 Z2791 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z380,Z4343,Z380,Z380⟩,⟨Z1235,Z5418,Z1235,Z1235⟩,⟨Z2171,(R Z6422 u44 44),Z2171,Z2171⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7370 u44 44),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4670 u63 63) u127 127),Z541,Z541⟩,⟨(R u29 Z1468 29),Z5687,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3852,(R Z7708 u92 92),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4925,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1737 u38 38),Z6134,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2554 113),Z6846,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4119 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1139,Z5141,Z1139,Z1139⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z6309 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4398,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2211 u44 44),Z6460,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3328,(R (R Z7409 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z561,Z4739,Z561,Z561⟩,⟨(R u93 Z1493 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6620,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3582,(R (R Z7481 u16 16) u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7518 u92 92),(R u65 Z19 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z4783 u63 63) u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1529 93),(R Z6004 u44 44),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2469,(R Z6700 u64 64),Z2469,Z2469⟩⟩,⟨⟨(R Z165 u20 20),Z3980,(R Z7790 u64 64),(R Z165 u20 20)⟩,⟨(R u84 Z968 84),Z4997,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,(R Z6192 u92 92),Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z4202,Z332,Z332⟩,⟨Z1180,Z5222,Z1180,Z1180⟩,⟨Z2048,(R (R Z6342 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2999,(R (R Z7295 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z489,Z4470,Z489,Z489⟩,⟨Z1358,(R (R Z5541 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2241,(R (R Z6506 u44 44) u92 92),Z2241,Z2241⟩,⟨Z3394,(R (R Z7431 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R Z7567 u92 92),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4828,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6058 u92 92),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R Z6772 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4024,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5063,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1851,Z6238,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z7039,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z4313,Z357,Z357⟩,⟨Z1209,Z5261,Z1209,Z1209⟩,⟨(R u109 Z2116 109),Z6382,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3086 124),Z7315,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z509,(R (R Z4549 u63 63) u127 127),Z509,Z509⟩,⟨(R Z1408 u92 92),Z5610,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 Z2288 124),Z6552,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3463,(R (R Z7447 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z7673,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4888 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6108,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R Z6822 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4070,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1107,Z5105,Z1107,Z1107⟩,⟨Z1870,Z6284,Z1870,Z1870⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4352,Z386,Z386⟩,⟨(R u84 Z1244 84),Z5425,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2178,Z6432,Z2178,Z2178⟩,⟨(R u124 Z3309 124),(R Z7394 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z545,(R (R Z4689 u63 63) u127 127),Z545,Z545⟩,⟨(R u29 Z1475 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨Z3524,(R (R Z7466 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,Z7733,(R u65 Z116 65)⟩,⟨(R u84 Z922 84),Z4952,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1755 102),(R Z6144 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2558 113),Z6850,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4132,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1144,Z5150,Z1144,Z1144⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6314 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u49 Z2902 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4419 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,(R (R Z5493 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2219,(R Z6468 u44 44),Z2219,Z2219⟩,⟨Z3337,(R (R Z7413 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z6632 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3595,(R (R Z7486 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7524 u44 44),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4802,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u126 126),Z6016,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2478,(R (R Z6733 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u84 Z173 84),Z3994,Z7804,(R u84 Z173 84)⟩,⟨Z980,(R (R Z5011 u63 63) u127 127),Z980,Z980⟩,⟨Z1830,Z6202,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4210,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1186,Z5230,Z1186,Z1186⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 Z3028 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z496,Z4487,Z496,Z496⟩,⟨Z1368,(R (R Z5571 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2272,(R Z6520 u92 92),Z2272,Z2272⟩,⟨Z3422,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7641 u92 92),(R u1 Z40 1)⟩,⟨(R Z745 u16 16),Z4838,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1628 u64 64),Z6066,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z5072 u63 63) u127 127),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1855,(R Z6252 u92 92),Z1855,Z1855⟩,⟨Z2734,(R (R Z7069 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z365,Z4318,Z365,Z365⟩,⟨(R u56 Z1216 56),Z5271,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2133,Z6404,Z2133,Z2133⟩,⟨(R u124 Z3095 124),Z7323,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z518,Z4563,Z518,Z518⟩,⟨Z1412,(R (R Z5637 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z6560,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3488,(R (R Z7453 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7686 u64 64),Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4906,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6118,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6829 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4078,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1116,Z5117,Z1116,Z1116⟩,⟨(R u102 Z1963 102),(R (R Z6296 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2846 56),Z7085,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z398,(R (R Z4368 u63 63) u127 127),Z398,Z398⟩,⟨(R u29 Z1260 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2184,Z6440,Z2184,Z2184⟩,⟨Z3319,(R (R Z7401 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z551,(R (R Z4705 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6600 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3536,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,Z7742,(R u65 Z126 65)⟩,⟨Z926,Z4959,Z926,Z926⟩,⟨Z1773,Z6154,Z1773,Z1773⟩,⟨(R u49 Z2577 49),Z6861,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z302,Z4143,Z302,Z302⟩,⟨Z1148,(R (R Z5177 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u103 Z2011 103),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2946,(R (R Z7196 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z460,Z4427,Z460,Z460⟩,⟨Z1323,Z5509,Z1323,Z1323⟩,⟨Z2224,Z6476,Z2224,Z2224⟩,⟨Z3353,(R (R Z7418 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z579,Z4755,Z579,Z579⟩,⟨(R u29 Z1501 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6648 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3615,Z7492,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,Z7534,(R u65 Z27 65)⟩,⟨Z671,Z4813,Z671,Z671⟩,⟨(R u29 Z1556 29),Z6030,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2486 u80 80),Z6754,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u84 Z177 84),Z4002,Z7833,(R u84 Z177 84)⟩,⟨(R u84 Z1019 84),(R (R Z5041 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1839 u44 44),Z6210,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2628,(R (R Z6943 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z343,Z4227,Z343,Z343⟩,⟨Z1196,Z5240,Z1196,Z1196⟩,⟨(R u103 Z2065 103),(R Z6358 u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3035 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z500,(R (R Z4511 u63 63) u127 127),Z500,Z500⟩,⟨Z1380,Z5588,Z1380,Z1380⟩,⟨(R u124 Z2278 124),Z6534,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3451,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7651 u64 64),(R u1 Z44 1)⟩,⟨Z750,Z4849,Z750,Z750⟩,⟨(R (R Z1632 u16 16) u64 64),Z6080,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z244 u101 101),(R (R Z4048 u63 63) u127 127),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1065,Z5091,Z1065,Z1065⟩,⟨Z1861,Z6262,Z1861,Z1861⟩,⟨(R u102 Z2770 102),(R (R Z7073 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z374 u16 16),Z4322,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1229,(R (R Z5297 u63 63) u127 127),Z1229,Z1229⟩,⟨(R Z2158 u44 44),Z6414,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7342 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z525,Z4650,Z525,Z525⟩,⟨Z1425,Z5658,Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,(R (R Z7457 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R (R Z7698 u44 44) u92 92),(R u1 Z92 1)⟩,⟨Z883,Z4911,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6126 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6839,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,Z4095,Z284,Z284⟩,⟨Z1133,Z5132,Z1133,Z1133⟩,⟨(R u102 Z1967 102),(R (R Z6304 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2853 56),Z7091,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4381,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,(R Z6452 u92 92),Z2188,Z2188⟩,⟨Z3324,(R (R Z7405 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z557,Z4733,Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R Z5773 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6608,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3564,(R (R Z7474 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7749 u44 44),(R u65 Z130 65)⟩,⟨Z936,Z4968,Z936,Z936⟩,⟨(R u103 Z1796 103),Z6172,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z314,Z4162,Z314,Z314⟩,⟨Z1155,Z5208,Z1155,Z1155⟩,⟨(R u103 Z2022 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2970 u60 60),Z7206,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,Z4443,Z472,Z472⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨Z2232,Z6488,Z2232,Z2232⟩,⟨Z3372,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z593,(R (R Z4767 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1505 29),Z5984,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6664,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3619,Z7503,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R (R Z7515 u44 44) u92 92),(R u1 Z10 1)⟩,⟨(R Z613 u80 80),Z4773,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5996,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6690,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z159,Z3975,(R Z7775 u64 64),Z159⟩,⟨(R Z959 u20 20),(R (R Z4990 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z6180,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6918,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z4194,Z329,Z329⟩,⟨Z1169,Z5216,Z1169,Z1169⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6338 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z2987 124),(R Z7265 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z483,(R (R Z4466 u63 63) u127 127),Z483,Z483⟩,⟨(R Z1355 u92 92),Z5532,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2238,(R Z6500 u92 92),Z2238,Z2238⟩,⟨Z3385,(R (R (R Z7427 u16 16) u44 44) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7558,(R u65 Z32 65)⟩,⟨Z714,Z4820,Z714,Z714⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6769,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4012,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1028 84),Z5059,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1848,Z6228,Z1848,Z1848⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6950,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z353,(R (R Z4250 u63 63) u127 127),Z353,Z353⟩,⟨Z1203,Z5253,Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R Z6374 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3081 124),Z7311,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z506,Z4529,Z506,Z506⟩,⟨Z1403,Z5602,Z1403,Z1403⟩,⟨(R u124 Z2284 124),(R Z6544 u44 44),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3458,(R (R Z7444 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7662,(R u65 Z65 65)⟩,⟨(R Z774 u80 80),Z4862,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6096,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2522,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z259,Z4064,Z259,Z259⟩,⟨(R u93 Z1083 93),Z5102,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z6276,Z1867,Z1867⟩,⟨(R u56 Z2794 56),(R (R Z7078 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z382,Z4346,Z382,Z382⟩,⟨(R u84 Z1238 84),Z5419,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2175,(R Z6424 u44 44),Z2175,Z2175⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7371,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4671 u63 63) u127 127),Z542,Z542⟩,⟨(R u29 Z1470 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3503,(R (R Z7462 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7718 u92 92),(R u1 Z103 1)⟩,⟨(R Z907 u20 20),Z4926,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1749 102),Z6138,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2555 113),(R Z6847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4120 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1140,Z5142,Z1140,Z1140⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z6310 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7189 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4402,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z5467,Z1307,Z1307⟩,⟨(R Z2212 u44 44),Z6462,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3331,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z562,Z4740,Z562,Z562⟩,⟨(R u93 Z1494 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6622,Z2382,Z2382⟩,⟨Z3585,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7520 u92 92),(R u65 Z20 65)⟩,⟨(R (R Z617 u80 80) u92 92),Z4799,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,Z6704,Z2472,Z2472⟩⟩,⟨⟨(R Z166 u20 20),Z3983,(R Z7797 u44 44),(R Z166 u20 20)⟩,⟨(R u84 Z970 84),(R (R Z5001 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,Z6194,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4203,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1181,Z5224,Z1181,Z1181⟩,⟨(R u56 Z2049 56),(R (R Z6344 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R (R Z7296 u16 16) u80 80) u92 92),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z491,Z4471,Z491,Z491⟩,⟨(R Z1359 u92 92),Z5545,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2269,(R (R Z6508 u44 44) u92 92),Z2269,Z2269⟩,⟨Z3395,(R (R Z7432 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7576,(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4831,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6060 u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6773,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4026,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5066,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1852,Z6242,Z1852,Z1852⟩,⟨(R u113 Z2714 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z4314,Z359,Z359⟩,⟨(R u56 Z1210 56),Z5262,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2121 109),Z6386,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3089 124),Z7316,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z510,(R (R Z4550 u63 63) u127 127),Z510,Z510⟩,⟨(R Z1409 u92 92),Z5611,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2290,Z6554,Z2290,Z2290⟩,⟨Z3464,(R (R Z7449 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,Z7674,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4893 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z6110 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u49 Z2526 49),Z6823,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4071,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R (R Z1894 u38 38) u39 39),Z6288,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u56 Z2841 56),Z7082,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z389,(R (R Z4365 u63 63) u127 127),Z389,Z389⟩,⟨(R Z1251 u120 120),Z5426,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7398 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4690 u63 63) u127 127),Z547,Z547⟩,⟨(R u29 Z1477 29),Z5710,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3527,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,Z7735,(R u65 Z117 65)⟩,⟨(R u84 Z923 84),Z4953,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u102 Z1756 102),Z6146,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2574,(R Z6855 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z293 102),Z4134,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1145,Z5151,Z1145,Z1145⟩,⟨(R u103 Z2008 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2908 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4420 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z5494,Z1317,Z1317⟩,⟨Z2220,Z6470,Z2220,Z2220⟩,⟨Z3339,(R (R Z7414 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z567,(R (R Z4750 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1498 93),Z5964,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z6636 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3596,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7525,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4803,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R Z2483 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z174,Z3996,Z7806,Z174⟩,⟨Z988,Z5014,Z988,Z988⟩,⟨Z1831,Z6204,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z4211,Z340,Z340⟩,⟨Z1191,(R (R Z5234 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6350,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 Z3029 124),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z497,Z4490,Z497,Z497⟩,⟨Z1369,Z5572,Z1369,Z1369⟩,⟨(R u124 Z2274 124),(R Z6524 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3427,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7642 u64 64) u92 92),(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4839,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6070,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4045 u63 63) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,Z5088,Z1042,Z1042⟩,⟨Z1858,Z6254,Z1858,Z1858⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7070 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z366,Z4319,Z366,Z366⟩,⟨(R u56 Z1217 56),(R (R Z5276 u63 63) u127 127),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2136,(R Z6408 u92 92),Z2136,Z2136⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7332 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z519,Z4567,Z519,Z519⟩,⟨Z1414,(R (R Z5642 u63 63) u127 127),Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u61 61),Z6564,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3489,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R Z7687 u64 64),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4907,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6831 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z4083,Z281,Z281⟩,⟨Z1117,Z5120,Z1117,Z1117⟩,⟨(R u102 Z1964 102),(R (R Z6298 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u56 Z2847 56),Z7086,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4370,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1261 29),Z5443,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2185,Z6444,Z2185,Z2185⟩,⟨Z3320,(R (R Z7402 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z554,(R (R Z4706 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1486 93),Z5738,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z6602 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3538,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,Z7746,(R u65 Z127 65)⟩,⟨Z927,Z4961,Z927,Z927⟩,⟨(R Z1788 u39 39),Z6156,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6862 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z305,Z4146,Z305,Z305⟩,⟨Z1149,Z5178,Z1149,Z1149⟩,⟨(R u103 Z2012 103),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2953 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z465,Z4430,Z465,Z465⟩,⟨Z1327,Z5511,Z1327,Z1327⟩,⟨Z2225,Z6478,Z2225,Z2225⟩,⟨Z3355,(R (R Z7419 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4757,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z6656,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3616,(R Z7494 u44 44),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7536,(R u65 Z28 65)⟩,⟨Z688,Z4814,Z688,Z688⟩,⟨(R u29 Z1564 29),Z6034,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2487 u80 80),Z6755,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z178,Z4003,Z178,Z178⟩,⟨(R u84 Z1021 84),Z5042,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1840 u44 44),Z6216,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6944 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4228,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1197,Z5241,Z1197,Z1197⟩,⟨(R u102 Z2067 102),(R Z6360 u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3041,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z501,(R (R Z4512 u63 63) u127 127),Z501,Z501⟩,⟨Z1381,Z5592,Z1381,Z1381⟩,⟨Z2279,Z6536,Z2279,Z2279⟩,⟨Z3452,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7655,(R u1 Z45 1)⟩,⟨Z767,Z4852,Z767,Z767⟩,⟨Z1641,Z6082,Z1641,Z1641⟩,⟨(R u113 Z2517 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z4050,Z247,Z247⟩,⟨(R u93 Z1070 93),Z5095,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,(R Z6266 u44 44),Z1862,Z1862⟩,⟨(R u102 Z2779 102),(R (R Z7074 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z377 u16 16),Z4326,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1230,Z5298,Z1230,Z1230⟩,⟨(R Z2159 u44 44),Z6416,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7354,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z531,Z4651,Z531,Z531⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5662 u63 63) u127 127),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R Z6574 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,(R (R Z7458 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3848,(R (R Z7705 u44 44) u92 92),(R u1 Z99 1)⟩,⟨Z900,Z4916,Z900,Z900⟩,⟨Z1712,(R Z6128 u92 92),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6840,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z4104,Z285,Z285⟩,⟨Z1134,Z5133,Z1134,Z1134⟩,⟨(R u102 Z1968 102),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2856 56),Z7092,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4382,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),Z5457,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨Z3325,(R (R Z7406 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z558,Z4734,Z558,Z558⟩,⟨(R u93 Z1490 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6612,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,(R (R Z7477 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3879,(R (R Z7753 u44 44) u64 64),Z139⟩,⟨Z953,Z4974,Z953,Z953⟩,⟨(R u103 Z1798 103),(R (R Z6173 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z321,Z4170,Z321,Z321⟩,⟨Z1158,Z5209,Z1158,Z1158⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z6330 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u124 Z2975 124),(R Z7208 u44 44),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,Z4447,Z475,Z475⟩,⟨Z1350,Z5522,Z1350,Z1350⟩,⟨Z2234,(R Z6492 u64 64),Z2234,Z2234⟩,⟨Z3373,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z595,Z4769,Z595,Z595⟩,⟨(R u29 Z1506 29),(R Z5988 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6668,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3620,Z7506,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7516 u92 92),(R u1 Z11 1)⟩,⟨(R (R Z614 u80 80) u92 92),Z4774,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1527 93),Z5998,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2466,Z6692,Z2466,Z2466⟩⟩,⟨⟨(R Z162 u20 20),Z3976,(R Z7776 u44 44),(R Z162 u20 20)⟩,⟨(R Z960 u20 20),Z4991,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,Z6184,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4195,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1170,Z5217,Z1170,Z1170⟩,⟨Z2030,(R (R Z6340 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z2988 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z486,(R (R Z4467 u63 63) u127 127),Z486,Z486⟩,⟨(R Z1356 u92 92),Z5535,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2239,(R Z6502 u92 92),Z2239,Z2239⟩,⟨Z3392,(R (R Z7429 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7559,(R u65 Z34 65)⟩,⟨(R Z718 u80 80),(R (R Z4825 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z6052,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6770,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4022,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1031 84),Z5060,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,(R Z6230 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z6952 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R (R Z4251 u63 63) u127 127),Z354,Z354⟩,⟨Z1204,(R (R Z5257 u63 63) u127 127),Z1204,Z1204⟩,⟨(R u109 Z2110 109),(R Z6376 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3083 124),(R Z7313 u44 44),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z507,Z4530,Z507,Z507⟩,⟨Z1406,Z5603,Z1406,Z1406⟩,⟨(R u124 Z2285 124),Z6546,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3460,(R (R Z7445 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,Z7663,(R u65 Z66 65)⟩,⟨Z776,(R (R Z4867 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1656 u80 80),(R Z6098 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2523 49),Z6809,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z4066,Z261,Z261⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨Z1868,Z6278,Z1868,Z1868⟩,⟨(R u103 Z2829 103),(R (R Z7079 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z383,Z4349,Z383,Z383⟩,⟨(R u84 Z1239 84),Z5420,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2176,Z6426,Z2176,Z2176⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7376 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4672 u63 63) u127 127),Z543,Z543⟩,⟨(R u29 Z1473 29),Z5693,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R (R Z7463 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,(R Z7719 u92 92),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),Z4932,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1750 102),Z6140,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2556 113),Z6848,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,Z4123,Z290,Z290⟩,⟨Z1142,Z5143,Z1142,Z1142⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z6312 u16 16) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7190 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4417 u63 63) u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1309,(R (R Z5472 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2217,Z6464,Z2217,Z2217⟩,⟨Z3333,(R (R Z7411 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z563,Z4741,Z563,Z563⟩,⟨(R u93 Z1495 93),Z5954,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6624,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R (R Z7484 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R (R Z7521 u64 64) u92 92),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4800,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6012,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,(R Z6712 u64 64),Z2473,Z2473⟩⟩,⟨⟨(R Z167 u20 20),Z3990,(R (R Z7802 u44 44) u64 64),(R Z167 u20 20)⟩,⟨(R u84 Z971 84),Z5005,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,Z6196,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1183,Z5228,Z1183,Z1183⟩,⟨(R u56 Z2050 56),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7297 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z492,Z4476,Z492,Z492⟩,⟨Z1360,(R (R Z5550 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2270,(R Z6512 u92 92),Z2270,Z2270⟩,⟨Z3399,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R Z7577 u64 64),(R u1 Z38 1)⟩,⟨Z722,Z4833,Z722,Z722⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z4028,Z189,Z189⟩,⟨(R (R u84 Z1039 84) u92 92),Z5067,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1853,Z6244,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z7054,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z4316,Z360,Z360⟩,⟨(R u56 Z1211 56),(R (R Z5267 u63 63) u127 127),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2122 109),Z6392,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3090 124),Z7318,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z511,(R (R Z4551 u63 63) u127 127),Z511,Z511⟩,⟨(R Z1410 u92 92),(R (R Z5616 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2297 45),Z6556,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3465,(R (R Z7451 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,Z7678,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4897 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6112 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6825,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z275,Z4072,Z275,Z275⟩,⟨Z1111,Z5110,Z1111,Z1111⟩,⟨(R u102 Z1961 102),(R Z6292 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2843 56),Z7083,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z391,(R (R Z4366 u63 63) u127 127),Z391,Z391⟩,⟨Z1254,(R (R Z5430 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2182,Z6436,Z2182,Z2182⟩,⟨Z3317,(R (R Z7399 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z548,(R (R Z4691 u63 63) u127 127),Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5716 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6596,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3528,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7740 u64 64),(R u65 Z118 65)⟩,⟨(R u84 Z924 84),Z4955,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1762,Z6148,Z1762,Z1762⟩,⟨Z2575,(R Z6856 u44 44),Z2575,Z2575⟩⟩,⟨⟨Z294,Z4138,Z294,Z294⟩,⟨Z1146,(R (R Z5156 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u103 Z2009 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2933 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1321,(R (R Z5498 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2222,Z6472,Z2222,Z2222⟩,⟨Z3351,(R (R Z7415 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z568,Z4751,Z568,Z568⟩,⟨(R u93 Z1499 93),Z5968,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6638 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3613,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7532 u44 44),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4806,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z6024,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2484 u80 80),Z6750,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u84 Z175 84),Z3998,Z7808,(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),(R (R Z5020 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1834,(R Z6206 u44 44),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4215,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1193,Z5236,Z1193,Z1193⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6352,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u124 Z3033 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z498,Z4492,Z498,Z498⟩,⟨Z1370,(R (R Z5576 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u124 Z2276 124),(R Z6528 u92 92),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3430,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7645 u44 44),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z4844,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6074 u44 44),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4046 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z5089,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z6256,Z1859,Z1859⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z369,Z4320,Z369,Z369⟩,⟨(R u56 Z1221 56),Z5292,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2156,Z6410,Z2156,Z2156⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7336 u44 44),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z522,(R (R Z4586 u63 63) u127 127),Z522,Z522⟩,⟨Z1416,(R (R Z5646 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z6568 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,(R (R Z7455 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7689 u92 92),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4908,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6832 u44 44) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4084,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1119,Z5122,Z1119,Z1119⟩,⟨(R u102 Z1965 102),(R (R Z6300 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u56 Z2850 56),(R Z7088 u44 44),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4374,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨Z2186,(R Z6446 u64 64),Z2186,Z2186⟩,⟨Z3321,(R (R Z7403 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z555,(R (R Z4707 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1487 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6604 u44 44),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3540,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R Z7747 u64 64),(R u65 Z128 65)⟩,⟨Z929,(R (R Z4965 u63 63) u127 127),Z929,Z929⟩,⟨Z1789,Z6158,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6863 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z306,Z4151,Z306,Z306⟩,⟨Z1153,(R (R Z5182 u63 63) u127 127),Z1153,Z1153⟩,⟨(R u103 Z2013 103),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2964 62),(R (R Z7200 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z470,Z4432,Z470,Z470⟩,⟨Z1328,Z5516,Z1328,Z1328⟩,⟨Z2229,Z6480,Z2229,Z2229⟩,⟨Z3357,(R (R Z7420 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4758,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),Z5976,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6658,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3617,Z7495,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7546 u44 44),(R u65 Z29 65)⟩,⟨Z689,Z4815,Z689,Z689⟩,⟨(R u29 Z1565 29),Z6036,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6758,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4006,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1022 84),(R (R Z5046 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1845,Z6218,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4231,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1198,Z5242,Z1198,Z1198⟩,⟨(R u102 Z2069 102),Z6362,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z3051 u127 127),Z7307,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z502,Z4516,Z502,Z502⟩,⟨Z1382,Z5593,Z1382,Z1382⟩,⟨(R u124 Z2280 124),Z6538,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3454,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7659 u64 64),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z4854,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1647,Z6084,Z1647,Z1647⟩,⟨(R u113 Z2518 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z249,Z4051,Z249,Z249⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z6268 u44 44),Z1863,Z1863⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4332,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1232 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2164,Z6418,Z2164,Z2164⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7356,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,Z4654,Z536,Z536⟩,⟨(R (R Z1438 u20 20) u60 60),Z5666,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R Z6576 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,(R (R Z7459 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3849,(R Z7706 u92 92),(R u1 Z100 1)⟩,⟨Z901,(R (R Z4920 u63 63) u127 127),Z901,Z901⟩,⟨(R Z1735 u38 38),Z6130,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2552 113),(R Z6841 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4117 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1136,(R (R Z5137 u63 63) u127 127),Z1136,Z1136⟩,⟨(R u102 Z1969 102),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2859 56),Z7093,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4383,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z6456,Z2209,Z2209⟩,⟨Z3326,(R (R Z7407 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z559,Z4737,Z559,Z559⟩,⟨(R u93 Z1491 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6614,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3572,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7757,Z141⟩,⟨Z954,(R (R Z4978 u63 63) u127 127),Z954,Z954⟩,⟨(R u103 Z1808 103),(R (R Z6174 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R Z6877 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4186 u63 63) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1160,Z5210,Z1160,Z1160⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z6332 u16 16) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u124 Z2976 124),(R Z7214 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z476,Z4450,Z476,Z476⟩,⟨Z1351,Z5525,Z1351,Z1351⟩,⟨Z2235,(R Z6494 u92 92),Z2235,Z2235⟩,⟨Z3375,(R (R Z7424 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z600,Z4770,Z600,Z600⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5990,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6672 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3632,(R Z7511 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31817 ok31817)
