import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s16756 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900825483422728238) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581121) (lf 1153055656166457382) (lf 1581121) (lf 1581121)) (lf 139104396091597) (lf 864785690951942188)) (node (node (lf 237595) (lf 138546787303478) (lf 237595) (lf 237595)) (node (lf 128107668906181) (lf 9076861041537218084932) (lf 128107668906181) (lf 128107668906181)) (lf 7986913337) (lf 123151745450051)) (node (node (lf 59926403915789) (lf 7969741112153366380552) (lf 59926403915789) (lf 59926403915789)) (lf 64327403610181) (lf 3408175) (lf 131948911968272)) (node (node (lf 93091568025198314593337364) (lf 8781713105571002810380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1892581) (lf 3506553) (lf 9298023790048298139676))) (node (node (node (lf 13221666949) (lf 138546787303470) (lf 13221666949) (lf 13221666949)) (node (lf 1614019) (lf 7969930285327948841008) (lf 1614019) (lf 1614019)) (lf 1958123) (lf 864790095440904244)) (node (node (lf 1368227) (lf 1008911876090396736) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1153049061915164752) (lf 59928820162573) (lf 59928820162573)) (lf 14020088513050675347516) (lf 1135039055815114819)) (node (node (lf 8707655931444491223180) (lf 7969876220142187741192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5973401685) (lf 3408193) (lf 1080976068271767568)) (node (node (lf 3825655861) (lf 7674593222366639472676) (lf 3825655861) (lf 3825655861)) (lf 7315693637) (lf 98966985670672) (lf 1134992876326535196))) (node (node (node (lf 112711552835717) (lf 918833285802065972) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503794375) (lf 7305793459875714990136) (lf 15503794375) (lf 15503794375)) (lf 141303419347153) (lf 900827140743299136)) (node (node (lf 15436406946) (lf 1008918473160179788) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 9076870070726705397868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17249050865) (lf 864785690750451728)) (node (node (lf 3288719377) (lf 6493920523659648335884) (lf 3288719377) (lf 3288719377)) (lf 1810525) (lf 3244369) (lf 774704903452196892)) (node (node (lf 516139) (lf 8707755005684329529380) (lf 516139) (lf 516139)) (lf 15638257831) (lf 123158389325840) (lf 900814488306368556))) (node (node (node (lf 10182981059645553156100) (lf 1080969471201902646) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 57730333745221) (lf 7674737355146901635140) (lf 57730333745221) (lf 57730333745221)) (lf 7852433461) (lf 109956934729795)) (node (node (lf 3825508361) (lf 140751984877656) (lf 3825508361) (lf 3825508361)) (lf 62127843418129) (lf 3178761) (lf 138546786975760)) (node (node (lf 12886352044) (lf 8707655913298387664908) (lf 12886352044) (lf 12886352044)) (lf 16980353181) (lf 3440993) (lf 810733700605444124)) (node (node (lf 4094009373) (lf 8707655927592038826022) (lf 4094009373) (lf 4094009373)) (lf 128108541542600) (lf 918823944650850332) (lf 1008900880974135340)))) (node (node (node (node (lf 1089541) (lf 1080969471201902638) (lf 1089541) (lf 1089541)) (node (lf 141300197728441) (lf 8707691961886615994416) (lf 141300197728441) (lf 141300197728441)) (lf 139104127393965) (lf 1008900880973979692)) (node (node (lf 103364630315148) (lf 7527172407557188288576) (lf 103364630315148) (lf 103364630315148)) (node (lf 128107668906121) (lf 1153035867104346182) (lf 128107668906121) (lf 128107668906121)) (lf 7852597337) (lf 138549404860500)) (node (node (lf 90673421238057828838834188) (lf 1153012773199069192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 102762089264516544363790356) (lf 3424565) (lf 105558753935376)) (node (node (lf 9002857885867424759972) (lf 1153055654421626892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876131) (lf 3391869) (lf 9298059818845317169180))) (node (node (node (lf 4764803079) (lf 900818886352879668) (lf 4764803079) (lf 4764803079)) (node (lf 1613893) (lf 8560262124484747264048) (lf 1613893) (lf 1613893)) (lf 62129454063665) (lf 107214463991860)) (node (node (lf 3557138469) (lf 8855446067257749012544) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939109294114947084) (lf 1153055658985029712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141304224719085) (lf 810733698323546128)) (node (node (lf 61026049810471) (lf 7969885227341442498568) (lf 61026049810471) (lf 61026049810471)) (lf 5973385289) (lf 3522881) (lf 131948912214032)) (node (node (lf 466999) (lf 9076545771971115532324) (lf 466999) (lf 466999)) (lf 15638241477) (lf 105564055535632) (lf 810742494416715820))) (node (node (node (lf 112161729912964) (lf 98961818550324) (lf 112161729912964) (lf 112161729912964)) (node (lf 48933166964805) (lf 1153030368606601272) (lf 48933166964805) (lf 48933166964805)) (lf 132506789224625) (lf 105558888177728)) (node (node (lf 3825524773) (lf 9298167931624653324364) (lf 3825524773) (lf 3825524773)) (lf 16040730823) (lf 17248952513) (lf 94563771711504)) (node (node (lf 62125695688721) (lf 7969732107153134878732) (lf 62125695688721) (lf 62125695688721)) (lf 6510321693) (lf 3539285) (lf 810733698323693596)) (node (node (lf 94905178124558540946620442) (lf 9002947946860493013028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16577781959) (lf 138549404860432) (lf 7527136367765052981292))) (node (node (node (lf 99516339626117) (lf 1008916274136809526) (lf 99516339626117) (lf 99516339626117)) (node (lf 48933703852041) (lf 7969930296323065118788) (lf 48933703852041) (lf 48933703852041)) (lf 138554908754148) (lf 1135017065582231619)) (node (node (lf 7046897713) (lf 8707493781512778776584) (lf 7046897713) (lf 7046897713)) (lf 62128917192721) (lf 3440925) (lf 918833285130780688)) (node (node (lf 131954281685164) (lf 8707691942095406694412) (lf 131954281685164) (lf 131954281685164)) (lf 6510288977) (lf 3539297) (lf 864776894657511452)) (node (node (lf 12953559213) (lf 8560118003799113007142) (lf 12953559213) (lf 12953559213)) (lf 15906726059) (lf 89620667351068) (lf 9298167914032467279916)))) (node (node (node (node (lf 4630814725) (lf 1008918473160097838) (lf 4630814725) (lf 4630814725)) (node (lf 1153027620096901296) (lf 7305793455477668479024) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 9298226494919463764140) (lf 1135001675037114412)) (node (node (lf 990895282651824268) (lf 8855337980866691924032) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8560262138234951729288) (lf 1153049061244076102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1693418338862825560) (lf 131948912230467)) (node (node (lf 95119232770189) (lf 8560081958509419560968) (lf 95119232770189) (lf 95119232770189)) (lf 12617996333166656897094) (lf 3424567) (lf 1135012667535654928)) (node (node (lf 9002857885867424645268) (lf 1153018271562596372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892515) (lf 3506557) (lf 8855355975473992138780))) (node (node (node (lf 13422895236) (lf 7527136372163099492404) (lf 13422895236) (lf 13422895236)) (node (lf 112713432342661) (lf 8707908134668730171440) (lf 112713432342661) (lf 112713432342661)) (lf 132507192107241) (lf 1080962877555081268)) (node (node (lf 1026919682631049378) (lf 1135017065582329928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130306155323589) (lf 1153049062452035672) (lf 130306155323589) (lf 130306155323589)) (lf 1153060609204125884) (lf 85767544340496)) (node (node (lf 11142328850567662002218) (lf 8560226073697495678984) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 1007709) (lf 3162439) (lf 138546787303440)) (node (node (lf 532537) (lf 7969786163542802956324) (lf 532537) (lf 532537)) (lf 16443547845) (lf 112161125400592) (lf 1080958476085477420))) (node (node (node (lf 3288473613) (lf 1135006070466068532) (lf 3288473613) (lf 3288473613)) (node (lf 57729796874311) (lf 9076770962947600744504) (lf 57729796874311) (lf 57729796874311)) (lf 16443662547) (lf 1080969474624847936)) (node (node (lf 3288653833) (lf 1080987063388209236) (lf 3288653833) (lf 3288653833)) (lf 1958091) (lf 141304224555201) (lf 98959536537616)) (node (node (lf 35737416605713) (lf 7674593209172499939340) (lf 35737416605713) (lf 35737416605713)) (lf 8389369933) (lf 3490135) (lf 85767544487964)) (node (node (lf 12617924778) (lf 8707836070477622345764) (lf 12617924778) (lf 12617924778)) (lf 7584161865) (lf 810737553593761820) (lf 9298023798844391161900))) (node (node (node (lf 1777813) (lf 1008918473160097846) (lf 1777813) (lf 1777813)) (node (lf 128106595147973) (lf 1153035866970128452) (lf 128106595147973) (lf 128106595147973)) (lf 1135041812513980596) (lf 1008918477656555596)) (node (node (lf 3154468875) (lf 6789140484234552836104) (lf 3154468875) (lf 3154468875)) (lf 16174948557) (lf 3309861) (lf 1080962874132037648)) (node (node (lf 133052988022946) (lf 1153030365653811212) (lf 133052988022946) (lf 133052988022946)) (lf 141302345474257) (lf 3408241) (lf 1080949679992520732)) (node (node (lf 12685058205) (lf 1153022670817132582) (lf 12685058205) (lf 12685058205)) (lf 68727060930637) (lf 1008913529384468508) (lf 1008905279020367918)))) (node (node (node (node (lf 10000375941) (lf 123151745450030) (lf 10000375941) (lf 10000375941)) (node (lf 565315) (lf 7969885249331675054128) (lf 565315) (lf 565315)) (lf 16175194347) (lf 123156241842222)) (node (node (lf 6510092305) (lf 8265060184905422045248) (lf 6510092305) (lf 6510092305)) (node (lf 1925323) (lf 8707836094666878156880) (lf 1925323) (lf 1925323)) (lf 1693417238545760312) (lf 1135030262339436640)) (node (node (lf 103915728511117) (lf 8560117987306438590472) (lf 103915728511117) (lf 103915728511117)) (lf 12618104422856248672326) (lf 3359035) (lf 1135017065582231568)) (node (node (lf 11437512781245968695334) (lf 9076897043945958047764) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1990851) (lf 85766403489808) (lf 1080949679992766492))) (node (node (node (lf 42334217707533) (lf 9298023803242437673012) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026930679425286276) (lf 9076861030542101807152) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507192074417) (lf 123158389325878)) (node (node (lf 3691372583) (lf 112155958083660) (lf 3691372583) (lf 3691372583)) (node (lf 121509793800333) (lf 9076897081329353392216) (lf 121509793800333) (lf 121509793800333)) (lf 17181884654) (lf 1134992876326060048)) (node (node (lf 35737416622125) (lf 1153040260990173192) (lf 35737416622125) (lf 35737416622125)) (lf 614427) (lf 3440973) (lf 6641602571436743295004)) (node (node (lf 499763) (lf 7674674287159932289060) (lf 499763) (lf 499763)) (lf 7449927719) (lf 10939449360) (lf 8264952087519248678956))) (node (node (node (lf 5436219409) (lf 900825483422728246) (lf 5436219409) (lf 5436219409)) (node (lf 57729259986953) (lf 9003074058645175894072) (lf 57729259986953) (lf 57729259986953)) (lf 16309182643) (lf 918844280247222339)) (node (node (lf 7046750217) (lf 1135039055815114838) (lf 7046750217) (lf 7046750217)) (lf 62127843418185) (lf 3449251) (lf 5637521424)) (node (node (lf 7583834161) (lf 7231916387398939181068) (lf 7583834161) (lf 7583834161)) (lf 16980386013) (lf 3440987) (lf 1134992876326207516)) (node (node (lf 8389140541) (lf 6789194543922755797030) (lf 8389140541) (lf 8389140541)) (lf 132506789404873) (lf 864780749122306076) (lf 918828887755554860))) (node (node (node (lf 12416360585) (lf 131948912214070) (lf 12416360585) (lf 12416360585)) (node (lf 119310502125705) (lf 9076770969544670511172) (lf 119310502125705) (lf 119310502125705)) (lf 7986667575) (lf 1080976073842098252)) (node (node (lf 1417261) (lf 9002749773083725561864) (lf 1417261) (lf 1417261)) (lf 132506252353741) (lf 3457325) (lf 112155286749200)) (node (node (lf 64325255864357) (lf 8781587004781436207116) (lf 64325255864357) (lf 64325255864357)) (lf 140752589652184) (lf 3375481) (lf 864776895999770652)) (node (node (lf 16980091037) (lf 9076843010646034153510) (lf 16980091037) (lf 16980091037)) (lf 132507057873069) (lf 1134992876326379548) (lf 5771804718))))) (node (node (node (node (node (lf 1335429) (lf 105558753935406) (lf 1335429) (lf 1335429)) (node (lf 4362543153) (lf 7674674293757002055728) (lf 4362543153) (lf 4362543153)) (lf 139104396091565) (lf 900814488306475052)) (node (node (lf 1286173) (lf 1080987063388209206) (lf 1286173) (lf 1286173)) (node (lf 119310502109321) (lf 1153051260133146692) (lf 119310502109321) (lf 119310502109321)) (lf 7986815065) (lf 123158389325908)) (node (node (lf 90671650296583557193433100) (lf 8560036922513145774088) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 48933972254741) (lf 3440943) (lf 138546787041296)) (node (node (lf 93091568025198314593222676) (lf 9003074034455920082956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1925349) (lf 3539321) (lf 900805693018800156))) (node (node (node (lf 13221798021) (lf 1080987063388209198) (lf 13221798021) (lf 13221798021)) (node (lf 1630403) (lf 8560226095687728234544) (lf 1630403) (lf 1630403)) (lf 1958119) (lf 900818886352986164)) (node (node (lf 1400995) (lf 1008911876090413120) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 9003074071839315427408) (lf 59928551661581) (lf 59928551661581)) (lf 14020088513050675216444) (lf 1135039060579942512)) (node (node (lf 8707709974640019669132) (lf 8560172030501967134728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510288983) (lf 3440961) (lf 1135019264605519888)) (node (node (lf 3825655861) (lf 7969741127546529169444) (lf 3825655861) (lf 3825655861)) (lf 6778560549) (lf 98960543219728) (lf 8855446047466539712540))) (node (node (node (lf 112711552966797) (lf 8265060178308352278580) (lf 112711552966797) (lf 112711552966797)) (node (lf 126457260597442) (lf 1153029269094957112) (lf 126457260597442) (lf 126457260597442)) (lf 141303419347121) (lf 918839888039215168)) (node (node (lf 15436406946) (lf 1080976068271849548) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898083468) (lf 1153055660864077932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249050849) (lf 900814488306286608)) (node (node (lf 7583703087) (lf 6125057699778824273932) (lf 7583703087) (lf 7583703087)) (lf 6510321749) (lf 3375445) (lf 774704903586414620)) (node (node (lf 516123) (lf 1153030367264423972) (lf 516123) (lf 516123)) (lf 16577847527) (lf 131952334995472) (lf 1008900880973873196))) (node (node (node (lf 10537312389) (lf 1135012667535654966) (lf 10537312389) (lf 10537312389)) (node (lf 48933166948361) (lf 7969885260326791331908) (lf 48933166948361) (lf 48933166948361)) (lf 68727329169461) (lf 109964249710664)) (node (node (lf 7046897701) (lf 6493884492663606050824) (lf 7046897701) (lf 7046897701)) (lf 62128917192777) (lf 3227913) (lf 98959670804496)) (node (node (lf 16107577516) (lf 9002803818478277361676) (lf 16107577516) (lf 16107577516)) (lf 1135030266232406172) (lf 3473761) (lf 8264952078723155656732)) (node (node (lf 8389107757) (lf 9002803832771928522790) (lf 8389107757) (lf 8389107757)) (lf 131957033582792) (lf 918820090991370268) (lf 1080958476085805100)))) (node (node (node (node (lf 872488965) (lf 1135012667535654958) (lf 872488965) (lf 872488965)) (node (lf 141300197728433) (lf 9002839867066505691184) (lf 141300197728433) (lf 141300197728433)) (lf 9298240007368016167116) (lf 1008913530458210348)) (node (node (lf 120956816359564) (lf 900825484228100160) (lf 120956816359564) (lf 120956816359564)) (node (lf 8560262142083443769540) (lf 8560262136579375169606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7852597305) (lf 138546787287107)) (node (node (lf 97318390292645) (lf 6789194527430081380360) (lf 97318390292645) (lf 97318390292645)) (lf 102762974726248130400632852) (lf 3522869) (lf 105558888153104)) (node (node (lf 9002857885867424759956) (lf 9002749779680795328532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925351) (lf 3416479) (lf 918820091528314908))) (node (node (node (lf 4899086345) (lf 1008905279020384308) (lf 4899086345) (lf 4899086345)) (node (lf 46734412161093) (lf 8707836077074692112432) (lf 46734412161093) (lf 46734412161093)) (lf 13577312605488510795824) (lf 98961818411060)) (node (node (lf 88255274414894044026257412) (lf 9298167925027583557696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100344827939107644646129676) (lf 1153056758496673872) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141304224653501) (lf 85765531074576)) (node (node (lf 11142112670088899674150) (lf 8560181037701221892104) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 6510288969) (lf 3547567) (lf 138546787287056)) (node (node (lf 4362543157) (lf 6789194542823244169252) (lf 4362543157) (lf 4362543157)) (lf 15638241445) (lf 105557613084688) (lf 864785690750468140))) (node (node (node (lf 112161730035853) (lf 1008905279020630068) (lf 112161730035853) (lf 112161730035853)) (node (lf 57729259987013) (lf 1153035866164822072) (lf 57729259987013) (lf 57729259987013)) (lf 141303419117745) (lf 1008911880586788928)) (node (node (lf 2617548809) (lf 9298239989218691383372) (lf 2617548809) (lf 2617548809)) (lf 1712327) (lf 17248821441) (lf 1008900880973791248)) (node (node (lf 4362477613) (lf 9002749775282748817420) (lf 4362477613) (lf 4362477613)) (lf 6241820749) (lf 3359063) (lf 85765531222044)) (node (node (lf 1548467) (lf 9076734923155465437220) (lf 1548467) (lf 1548467)) (lf 16577781927) (lf 138546787147792) (lf 864785692227010604))) (node (node (node (lf 98966516703364) (lf 1080973869248479286) (lf 98966516703364) (lf 98966516703364)) (node (lf 57729796874249) (lf 8560226106682844512324) (lf 57729796874249) (lf 57729796874249)) (lf 1135041812513980596) (lf 1135017070347386952)) (node (node (lf 7046832137) (lf 9002641686692668473352) (lf 7046832137) (lf 7046832137)) (lf 12396716465226405969936) (lf 3473693) (lf 98961684070416)) (node (node (lf 1466419) (lf 7969876222341210996748) (lf 1466419) (lf 1466419)) (lf 12986944728738600517712) (lf 3309923) (lf 900805692213346332)) (node (node (lf 12953559197) (lf 8707691956389057855526) (lf 12953559197) (lf 12953559197)) (lf 16040943787) (lf 85767678877724) (lf 98959670804526)))) (node (node (node (node (lf 9463472261) (lf 1080976068271767598) (lf 9463472261) (lf 9463472261)) (node (lf 140750441906360) (lf 7674728336952530599984) (lf 140750441906360) (lf 140750441906360)) (lf 9298240007367613317292) (lf 1135001672419401772)) (node (node (lf 4362313745) (lf 9298059838636526469184) (lf 4362313745) (lf 4362313745)) (node (lf 8560262142083443769480) (lf 9076861042636729712710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1693418338862825528) (lf 138546787303491)) (node (node (lf 130303739125901) (lf 8707655911099364409352) (lf 130303739125901) (lf 130303739125901)) (lf 12618104422856315822162) (lf 3473719) (lf 109956800512016)) (node (node (lf 11437260579666835947558) (lf 9076626827968315326484) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1990891) (lf 3539325) (lf 9298077833243826683932))) (node (node (node (lf 1155085) (lf 864790090273521716) (lf 1155085) (lf 1155085)) (node (lf 1026932878649893058) (lf 9076843016143592292400) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 141303419363565) (lf 1135006073083625524)) (node (node (lf 1026915284114751620) (lf 1008916274136924232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 9003074076237361938520) (lf 114912724033677) (lf 114912724033677)) (lf 1153060608667254972) (lf 85767678558224)) (node (node (lf 11142328850567662002214) (lf 1153035862943596552) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 778323) (lf 3408201) (lf 1080987063388209168)) (node (node (lf 12953526453) (lf 8560081973902582349860) (lf 12953526453) (lf 12953526453)) (lf 16443547813) (lf 112155286855696) (lf 7084360466799689891884))) (node (node (node (lf 5435957261) (lf 8855446060660679245876) (lf 5435957261) (lf 5435957261)) (node (lf 44535120453641) (lf 9003056044246666379320) (lf 44535120453641) (lf 44535120453641)) (lf 16443662515) (lf 1080969471201927232)) (node (node (lf 7046832167) (lf 1135030259721961556) (lf 7046832167) (lf 7046832167)) (lf 1958087) (lf 141303419248833) (lf 3624255504)) (node (node (lf 62126769446957) (lf 8560036924712169029644) (lf 62126769446957) (lf 62126769446957)) (lf 6241755165) (lf 3539287) (lf 85767678705692)) (node (node (lf 4362575925) (lf 9076861023945032040484) (lf 4362575925) (lf 4362575925)) (lf 925801) (lf 810733699330375708) (lf 8265042159511796252716))) (node (node (node (lf 1515657) (lf 1080976068271767606) (lf 1515657) (lf 1515657)) (node (lf 110514274869385) (lf 8560262135479863541828) (lf 110514274869385) (lf 110514274869385)) (lf 138554908639412) (lf 1008918473160097859)) (node (node (lf 7181033515) (lf 7674584199774221926408) (lf 7181033515) (lf 7181033515)) (lf 15101206729) (lf 3375405) (lf 1135006070465789968)) (node (node (lf 1482805) (lf 7969930265536739541004) (lf 1482805) (lf 1482805)) (lf 141302345441489) (lf 3457393) (lf 1134992876326273052)) (node (node (lf 16980091061) (lf 1153030367398641702) (lf 16980091061) (lf 16980091061)) (lf 68727060930605) (lf 1080953531236483100) (lf 1080962874132037678)))) (node (node (node (node (lf 11074117765) (lf 138546787287086) (lf 11074117765) (lf 11074117765)) (node (lf 581699) (lf 8560181059691454447664) (lf 581699) (lf 581699)) (lf 16175194347) (lf 123158389325870)) (node (node (lf 303139) (lf 8855355995265201438784) (lf 303139) (lf 303139)) (node (lf 59928551710789) (lf 9002983999846767853648) (lf 59928551710789) (lf 59928551710789)) (lf 1024123) (lf 1135030259721961539)) (node (node (lf 130304812916909) (lf 1153022668803866632) (lf 130304812916909) (lf 130304812916909)) (lf 1777753) (lf 3473723) (lf 112155823800336)) (node (node (lf 11437512784544570728486) (lf 1153055654958497812) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 1990819) (lf 94568939094032) (lf 1134992876326518812))) (node (node (node (lf 42334217805837) (lf 900818887158333492) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026932878448541828) (lf 1153051258790969392) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 141303419363505) (lf 131952334995510)) (node (node (lf 30239724199943) (lf 1008918473160163404) (lf 30239724199943) (lf 30239724199943)) (node (lf 8707854109071898132676) (lf 9003074085033454960744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2097398) (lf 94561087356944)) (node (node (lf 26941189365777) (lf 1153049057083326472) (lf 26941189365777) (lf 26941189365777)) (lf 104576584825608356753915930) (lf 3457357) (lf 774704901438930972)) (node (node (lf 499755) (lf 8560118002699601379364) (lf 499755) (lf 499755)) (lf 16040927463) (lf 5771911184) (lf 8855247897879028072492))) (node (node (node (lf 1220629) (lf 918839882200645686) (lf 1220629) (lf 1220629)) (node (lf 48933703852101) (lf 9076861034940148318264) (lf 48933703852101) (lf 48933703852101)) (lf 2007157) (lf 918844288233209928)) (node (node (lf 3825606693) (lf 9298240000213807661152) (lf 3825606693) (lf 3825606693)) (lf 44535388905489) (lf 3482023) (lf 5771739152)) (node (node (lf 7583703057) (lf 7305703363693911605260) (lf 7583703057) (lf 7583703057)) (lf 15101304989) (lf 3318163) (lf 810733698457960476)) (node (node (lf 4094074925) (lf 7674638259462424887334) (lf 4094074925) (lf 4094074925)) (lf 132506789388489) (lf 864776894858919964) (lf 8265060173910305767468))) (node (node (node (lf 14564139157) (lf 138546787287094) (lf 14564139157) (lf 14564139157)) (node (lf 128106595147913) (lf 1153040265016705092) (lf 128106595147913) (lf 128106595147913)) (lf 16577872102) (lf 1135019264605519939)) (node (node (lf 26941055082509) (lf 1153011673687425032) (lf 26941055082509) (lf 26941055082509)) (lf 132506252353737) (lf 3506477) (lf 5637586960)) (node (node (lf 64324987297813) (lf 9002947933666353479692) (lf 64324987297813) (lf 64324987297813)) (lf 140752589652176) (lf 3408249) (lf 864776896133988380)) (node (node (lf 4362592311) (lf 1153049059096592422) (lf 4362592311) (lf 4362592311)) (lf 139104127639725) (lf 1135014318951071772) (lf 123151745204270))))) (node (node (node (node (node (lf 1597573) (lf 105558888153134) (lf 1597573) (lf 1597573)) (node (lf 11806208975238779568176) (lf 7969822198936891752496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057627309) (lf 918841537910636588)) (node (node (lf 1946329101) (lf 1135030259721961526) (lf 1946329101) (lf 1946329101)) (node (lf 128106595131529) (lf 7969930297422576746566) (lf 128106595131529) (lf 128106595131529)) (lf 7986815033) (lf 131952334995540)) (node (node (lf 90673421238059478307651620) (lf 9002758780282980319240) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 64327135043605) (lf 3457327) (lf 900825483422728208)) (node (node (lf 101716973740197) (lf 9076861010750892507148) (lf 101716973740197) (lf 101716973740197)) (lf 1990885) (lf 3187075) (lf 900805693153017884))) (node (node (node (lf 7231862348606289805445) (lf 1135030259721961518) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1663171) (lf 8707800048277673082928) (lf 1663171) (lf 1663171)) (lf 1974385) (lf 98966985932852)) (node (node (lf 1466531) (lf 1080969471202082880) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 9076861048134287851600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 14020088513050138345532) (lf 774704900767711248)) (node (node (lf 8707709976289488437388) (lf 1153029265873731592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5973401673) (lf 3473729) (lf 5772050448)) (node (node (lf 4362543159) (lf 8560036937906308562980) (lf 4362543159) (lf 4362543159)) (lf 15906709733) (lf 10939187216) (lf 9298167905236374257692))) (node (node (node (lf 94568470126724) (lf 8855355988668131672116) (lf 94568470126724) (lf 94568470126724)) (node (lf 1646665) (lf 8560181064089500958776) (lf 1646665) (lf 1646665)) (lf 141303419314385) (lf 918839882200670272)) (node (node (lf 15436406946) (lf 1135019264605601868) (lf 15436406946) (lf 15436406946)) (lf 14027415751) (lf 17249050817) (lf 918828887084204048)) (node (node (lf 35737416622097) (lf 6493992581253686394892) (lf 35737416622097) (lf 35737416622097)) (lf 6510321741) (lf 3391829) (lf 8264916049926136627228)) (node (node (lf 417835) (lf 7969930278730879074340) (lf 417835) (lf 417835)) (lf 16040911047) (lf 131948912074768) (lf 1080958476085542956))) (node (node (node (lf 12147990677) (lf 918844280247222326) (lf 12147990677) (lf 12147990677)) (node (lf 57729259970569) (lf 8560181070686570725444) (lf 57729259970569) (lf 57729259970569)) (lf 139104664576181) (lf 1080973869248479299)) (node (node (lf 7046733833) (lf 6789032397843495747592) (lf 7046733833) (lf 7046733833)) (lf 53331750363153) (lf 3277077) (lf 864790088797028368)) (node (node (lf 131954281685164) (lf 1153018271025725452) (lf 131954281685164) (lf 131954281685164)) (lf 6510338135) (lf 3490145) (lf 8855247889082935050268)) (node (node (lf 8389107741) (lf 9076590809066900946982) (lf 8389107741) (lf 8389107741)) (lf 131957033566408) (lf 89620667334684) (lf 1135001672419557420)))) (node (node (node (node (lf 4630618117) (lf 1008916274136809518) (lf 4630618117) (lf 4630618117)) (node (lf 141300197695665) (lf 9076626843361478115376) (lf 141300197695665) (lf 141300197695665)) (lf 9298240007368016167084) (lf 1080958479508570156)) (node (node (lf 120958896808084) (lf 900825484362317888) (lf 120958896808084) (lf 120958896808084)) (node (lf 7969930299079227113608) (lf 9002983994349209714758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7852466233) (lf 123151745466435)) (node (node (lf 97318390292621) (lf 7674638242969750470664) (lf 97318390292621) (lf 97318390292621)) (lf 102762974726246480931749908) (lf 3359031) (lf 1008911876090232848)) (node (node (lf 9002839869819446395028) (lf 9002758786880050085908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990887) (lf 3441021) (lf 918820091662532636))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132054068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97926090784102505085681668) (lf 8781623053369664536624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13577312605488242360368) (lf 1008905279020490804)) (node (node (lf 99517413499013) (lf 9298239982621621616704) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 9003056061838852423768) (lf 130305886871749) (lf 130305886871749)) (lf 1153060609204256988) (lf 864776894657298448)) (node (node (lf 91277957943850287122169894) (lf 1153030365385375752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15101272265) (lf 3260741) (lf 123151745466384)) (node (node (lf 4362543157) (lf 7305703376888051138596) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 109955995164688) (lf 94563771727916))) (node (node (node (lf 1140957193) (lf 1080962874132299828) (lf 1140957193) (lf 1140957193)) (node (lf 40136939708425) (lf 8560262128882793775160) (lf 40136939708425) (lf 40136939708425)) (lf 8892402629997261095088) (lf 1008911876090257472)) (node (node (lf 7046750245) (lf 123151745466452) (lf 7046750245) (lf 7046750245)) (lf 1958097) (lf 141304224686305) (lf 1080958476085461008)) (node (node (lf 3288702993) (lf 6494001588452941152268) (lf 3288702993) (lf 3288702993)) (lf 8389369941) (lf 3408215) (lf 864776894657445916)) (node (node (lf 1548459) (lf 1153035864822644772) (lf 1548459) (lf 1548459)) (lf 15503777959) (lf 138551552344080) (lf 8265006130714777223212))) (node (node (node (lf 1220745) (lf 1135017065582231606) (lf 1220745) (lf 1220745)) (node (lf 57730333745161) (lf 8707800059272789360708) (lf 57730333745161) (lf 57730333745161)) (lf 138554908754100) (lf 112155823800387)) (node (node (lf 7046897673) (lf 6125057697579801018376) (lf 7046897673) (lf 7046897673)) (lf 14027432137) (lf 3490077) (lf 98961818288144)) (node (node (lf 3691421747) (lf 7674737324360576057356) (lf 3691421747) (lf 3691421747)) (lf 123709890961617) (lf 3285391) (lf 85767678771228)) (node (node (lf 16980123837) (lf 9002839861568947552294) (lf 16980123837) (lf 16980123837)) (lf 1071986469458493610) (lf 1008895937198424092) (lf 864790088797028398)))) (node (node (node (node (lf 11074084997) (lf 1135019264605519918) (lf 11074084997) (lf 11074084997)) (node (lf 140750441906352) (lf 7969876242132420296752) (lf 140750441906352) (lf 140750441906352)) (lf 1957999) (lf 1135014320024813612)) (node (node (lf 6509797393) (lf 918839882737614912) (lf 6509797393) (lf 6509797393)) (node (lf 8560262142083443753096) (lf 1153051260267364422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1693418338862694456) (lf 1080987066810892384)) (node (node (lf 103915728511141) (lf 9002803816279254106120) (lf 103915728511141) (lf 103915728511141)) (lf 12618104419557713788998) (lf 3506487) (lf 1008916274136809488)) (node (node (lf 93696104730989123407855654) (lf 9076770943156391444500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1925315) (lf 3383707) (lf 85767679016988))) (node (node (node (lf 24740957921293) (lf 8265006135112823734324) (lf 24740957921293) (lf 24740957921293)) (node (lf 918844288368394372) (lf 1153049059767681072) (lf 918844288368394372) (lf 918844288368394372)) (lf 132507192107185) (lf 5637693494)) (node (node (lf 1026919682161262724) (lf 8855446071655795523656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960662733) (lf 9076861052532334362712) (lf 130306960662733) (lf 130306960662733)) (lf 1139544861982818492) (lf 1008892084880637968)) (node (node (lf 1450033) (lf 8560262102494514708488) (lf 1450033) (lf 1450033)) (lf 778315) (lf 3375437) (lf 1135030259721961488)) (node (node (lf 12886417588) (lf 8707655926492527198244) (lf 12886417588) (lf 12886417588)) (lf 15369543845) (lf 10939432976) (lf 7527082324569524437036))) (node (node (node (lf 3288473609) (lf 9298167918430513791028) (lf 3288473609) (lf 3288473609)) (node (lf 57730333745223) (lf 9076843020541638803512) (lf 57730333745223) (lf 57730333745223)) (lf 16577880275) (lf 1135012670153392192)) (node (node (lf 3825524745) (lf 1080987063388209238) (lf 3825524745) (lf 3825524745)) (lf 130855844004038) (lf 1157563658807279808) (lf 105557411610640)) (node (node (lf 62125695672337) (lf 8707610877302113878028) (lf 62125695672337) (lf 62125695672337)) (lf 8389369885) (lf 3359067) (lf 1008892084880785436)) (node (node (lf 4362575917) (lf 1153051257985663012) (lf 4362575917) (lf 4362575917)) (lf 7584161865) (lf 89620667088924) (lf 8855337969871575646252))) (node (node (node (lf 1777801) (lf 1135019264605519926) (lf 1777801) (lf 1777801)) (node (lf 128107132035271) (lf 8707836088069808390212) (lf 128107132035271) (lf 128107132035271)) (lf 2023543) (lf 1008918479804039244)) (node (node (lf 15772000427) (lf 7969732104954111623176) (lf 15772000427) (lf 15772000427)) (lf 16175079633) (lf 3391789) (lf 105557411676176)) (node (node (lf 29140480991253) (lf 8560226075896518934540) (lf 29140480991253) (lf 29140480991253)) (lf 1153045214430691536) (lf 3482023) (lf 7379562406379015110684)) (node (node (lf 12684992669) (lf 9076734924254977064998) (lf 12684992669) (lf 12684992669)) (lf 62129722466349) (lf 1080949679992627228) (lf 1135006070465789998)))) (node (node (node (node (lf 13221601413) (lf 123151745466414) (lf 13221601413) (lf 13221601413)) (node (lf 614467) (lf 8707755012281399296048) (lf 614467) (lf 614467)) (lf 16175194343) (lf 138546787147822)) (node (node (lf 319523) (lf 9298077853035035983936) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 1153040265822011472) (lf 59928820162629) (lf 59928820162629)) (lf 2072701) (lf 1135030264486920288)) (node (node (lf 6936768500368374268044) (lf 7305793433487435923464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53332287348821) (lf 3522875) (lf 112155958018064)) (node (node (lf 1515577) (lf 6494001601647080685604) (lf 1515577) (lf 1515577)) (lf 8929278100447367282850) (lf 94562496643088) (lf 1008892084881113116))) (node (node (node (lf 95118293049477) (lf 8265042163909842763828) (lf 95118293049477) (lf 95118293049477)) (node (lf 1630279) (lf 9076897059339120836656) (lf 1630279) (lf 1630279)) (lf 141303419347177) (lf 138546787147830)) (node (node (lf 56628540203047) (lf 1080976068271833164) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117504253868195217548) (lf 9076861061328427384936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2097390) (lf 810742494416699408)) (node (node (lf 62125695688749) (lf 9076861008551869251592) (lf 62125695688749) (lf 62125695688749)) (lf 1810635) (lf 3490125) (lf 7084324429206577840156)) (node (node (lf 499739) (lf 8707691955289546227748) (lf 499739) (lf 499739)) (lf 16577798375) (lf 123156241842192) (lf 9297969755648862617644))) (node (node (node (lf 46732801122323) (lf 105558888153142) (lf 46732801122323) (lf 46732801122323)) (node (lf 57729796874309) (lf 1153051259327840312) (lf 57729796874309) (lf 57729796874309)) (lf 8389566549) (lf 109956800512067)) (node (node (lf 3288637449) (lf 891820483057057819) (lf 3288637449) (lf 3288637449)) (lf 62128917192781) (lf 3514795) (lf 123151745138704)) (node (node (lf 62126769446929) (lf 7674638245168773726220) (lf 62126769446929) (lf 62126769446929)) (lf 16980353229) (lf 3375457) (lf 7084360458003596869660)) (node (node (lf 4094074909) (lf 7969786164642314584102) (lf 4094074909) (lf 4094074909)) (lf 1080992019110461640) (lf 900805692213452828) (lf 94563772039212))) (node (node (node (lf 14564139145) (lf 123151745466422) (lf 14564139145) (lf 14564139145)) (node (lf 128107132035269) (lf 9003056050843736145988) (lf 128107132035269) (lf 128107132035269)) (lf 7986913385) (lf 1135019269370642508)) (node (node (lf 59926672416805) (lf 6494001586253917896712) (lf 59926672416805) (lf 59926672416805)) (lf 5839167571) (lf 3522861) (lf 5771804688)) (node (node (lf 93089501971846011145191444) (lf 8707836057283482812428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 140752589619408) (lf 3424633) (lf 8265006121918684200988)) (node (node (lf 4362592303) (lf 9003074048749571244070) (lf 4362592303) (lf 4362592303)) (lf 132507057823949) (lf 810742501865848876) (lf 131948911968302))))) (node (node (node (node (node (lf 13020446852) (lf 1008911876090232878) (lf 13020446852) (lf 13020446852)) (node (lf 106115557171377) (lf 8560118009296671146032) (lf 106115557171377) (lf 106115557171377)) (lf 130307497500845) (lf 94563771899948)) (node (node (lf 85837127663780156267462668) (lf 1135039055815114806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107132035209) (lf 8560226107782356140102) (lf 128107132035209) (lf 128107132035209)) (lf 7986683961) (lf 131948912214083)) (node (node (lf 90673421238059478307651596) (lf 9076545756577952743432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 102762974726248130400632900) (lf 3506479) (lf 918839882200645648)) (node (node (lf 6936804533563976614036) (lf 9076897039547911536652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1876163) (lf 3375485) (lf 8265042150715703230492))) (node (node (node (lf 2617319431) (lf 1135039055815114798) (lf 2617319431) (lf 2617319431)) (node (lf 1728707) (lf 9002947953457562779696) (lf 1728707) (lf 1728707)) (lf 62129856913489) (lf 98961684193332)) (node (node (lf 1351717) (lf 1135012667535835200) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 9076897076931306881104) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 114852565098911132447113276) (lf 85764994203664)) (node (node (lf 61026184060967) (lf 7674737322161552801800) (lf 61026184060967) (lf 61026184060967)) (lf 6510288981) (lf 3506497) (lf 123151745450000)) (node (node (lf 4362543159) (lf 9002758795676143108132) (lf 4362543159) (lf 4362543159)) (lf 16443580645) (lf 4496736272) (lf 9298239962830412316700))) (node (node (node (lf 112160656171140) (lf 9298077846437966217268) (lf 112160656171140) (lf 112160656171140)) (node (lf 44535120453701) (lf 9002902921859335503928) (lf 44535120453701) (lf 44535120453701)) (lf 141303419314353) (lf 105558753960000)) (node (node (lf 3288653861) (lf 8855446073854818779212) (lf 3288653861) (lf 3288653861)) (lf 1712331) (lf 17248952545) (lf 94563637493776)) (node (node (lf 62126769446959) (lf 7305649320498383061004) (lf 62126769446959) (lf 62126769446959)) (lf 8389402717) (lf 3424597) (lf 9297933718055750565916)) (node (node (lf 417819) (lf 8560226089090658467876) (lf 417819) (lf 417819)) (lf 16040911015) (lf 131954482479120) (lf 1135001672419295276))) (node (node (node (lf 12147925125) (lf 109956800512054) (lf 12147925125) (lf 12147925125)) (node (lf 57730333810761) (lf 1153030369411907652) (lf 57730333810761) (lf 57730333810761)) (lf 139104664461493) (lf 1080973874818842696)) (node (node (lf 3825606665) (lf 7674476113383164837896) (lf 3825606665) (lf 3825606665)) (lf 62127843385361) (lf 3391773) (lf 900818886352863248)) (node (node (lf 16107700401) (lf 7674674273965792755724) (lf 16107700401) (lf 16107700401)) (lf 1843297) (lf 3514795) (lf 9297969746852769595420)) (node (node (lf 12953559221) (lf 7231952430489609371686) (lf 12953559221) (lf 12953559221)) (lf 16040960235) (lf 85767544659996) (lf 8855446056262632734764)))) (node (node (node (node (lf 4630683653) (lf 112155958018094) (lf 4630683653) (lf 4630683653)) (node (lf 106115490054320) (lf 1153022671488221232) (lf 106115490054320) (lf 106115490054320)) (lf 9298240007368015970476) (lf 1080971124496269356)) (node (node (lf 120958896808076) (lf 8265042170506912530496) (lf 120958896808076) (lf 120958896808076)) (node (lf 8560226109437932765320) (lf 1153040265150922822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047159865) (lf 123158389325910)) (node (node (lf 130304007577771) (lf 7969786148149640167432) (lf 130304007577771) (lf 130304007577771)) (lf 103367511432038939215151174) (lf 3408183) (lf 1080969471201902608)) (node (node (lf 9002857884217955877012) (lf 9002803822876323872788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892547) (lf 3473789) (lf 8265060165114212745244))) (node (node (node (lf 13490004101) (lf 7379562419573154644020) (lf 13490004101) (lf 13490004101)) (node (lf 97926681115943859833552900) (lf 9076770958549554233392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13577312604388730732592) (lf 1008913530995081268)) (node (node (lf 810742502000967812) (lf 1008916274136907848) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713566560397) (lf 9076843038133824847960) (lf 112713566560397) (lf 112713566560397)) (lf 1153060609204256956) (lf 918820090991050768)) (node (node (lf 11142328842871013457958) (lf 7969930263337716285448) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 15034163400) (lf 3293509) (lf 131948912230416)) (node (node (lf 466997) (lf 7674638258362913259556) (lf 466997) (lf 466997)) (lf 15906676933) (lf 109964249595920) (lf 1008900880973807660))) (node (node (node (lf 44531361882121) (lf 1008905279020646452) (lf 44531361882121) (lf 44531361882121)) (node (lf 48933703852103) (lf 9002983986652628320312) (lf 48933703852103) (lf 48933703852103)) (lf 16577896691) (lf 1008913531800387648)) (node (node (lf 3825606695) (lf 138546787303508) (lf 3825606695) (lf 3825606695)) (lf 1663175) (lf 141304224686273) (lf 1135001672419213328)) (node (node (lf 7583703085) (lf 6789149493632830849036) (lf 7583703085) (lf 7583703085)) (lf 6241820701) (lf 3424599) (lf 918820090991198236)) (node (node (lf 1466539) (lf 8560262117887677497380) (lf 1466539) (lf 1466539)) (lf 1908841) (lf 89620667023388) (lf 8855301941074556616748))) (node (node (node (lf 1515669) (lf 112155823800374) (lf 1515669) (lf 1515669)) (node (lf 99135754527527676485877828) (lf 9002947964452679057476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 134706416615604) (lf 112155958018115)) (node (node (lf 3154485291) (lf 6493992579054663139336) (lf 3154485291) (lf 3154485291)) (lf 15101206733) (lf 3522845) (lf 1008905279020367888)) (node (node (lf 16308936883) (lf 8707754992490189996044) (lf 16308936883) (lf 16308936883)) (lf 141302345474265) (lf 3375473) (lf 1008892084880850972)) (node (node (lf 12685058221) (lf 9076626837863919976486) (lf 12685058221) (lf 12685058221)) (lf 1941613) (lf 1008892084880957468) (lf 98961818288174)))) (node (node (node (node (lf 13221568645) (lf 5772050478) (lf 13221568645) (lf 13221568645)) (node (lf 140750441873584) (lf 8560172052492199690288) (lf 140750441873584) (lf 140750441873584)) (lf 62129856929839) (lf 105564055535662)) (node (node (lf 6510092317) (lf 918839882871832640) (lf 6510092317) (lf 6510092317)) (node (lf 1679563) (lf 8560262142076933308496) (lf 1679563) (lf 1679563)) (lf 1693418338057388088) (lf 1080987068958376032)) (node (node (lf 97318390243469) (lf 7674674271766769500168) (lf 97318390243469) (lf 97318390243469)) (lf 12618104422856315822150) (lf 3522871) (lf 1080973869248479248)) (node (node (lf 11437512784544570728498) (lf 9076861015148939018260) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 1925283) (lf 89620666875920) (lf 1008892084881096732))) (node (node (node (lf 42333143965709) (lf 8855301945472603127860) (lf 42333143965709) (lf 42333143965709)) (node (lf 8412634141899923931268) (lf 9003074054247129382960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141303419363561) (lf 123151745310774)) (node (node (lf 8412526040113556504708) (lf 9298167929425630068808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306960629957) (lf 1153051261475323992) (lf 130306960629957) (lf 130306960629957)) (lf 17181884654) (lf 1080949679992307728)) (node (node (lf 3288719405) (lf 9076770936559321677832) (lf 3288719405) (lf 3288719405)) (lf 778267) (lf 3391821) (lf 1135039055815114768)) (node (node (lf 516157) (lf 9002803831672416895012) (lf 516157) (lf 516157)) (lf 7449927751) (lf 5637693456) (lf 810742496698466348))) (node (node (node (lf 5435957257) (lf 9298239976024551850036) (lf 5435957257) (lf 5435957257)) (node (lf 48933166964745) (lf 1153049060304551992) (lf 48933166964745) (lf 48933166964745)) (lf 16577880243) (lf 1135012667535679552)) (node (node (lf 7046897703) (lf 1135030259721961558) (lf 7046897703) (lf 7046897703)) (lf 1712209) (lf 3293443) (lf 112155286683664)) (node (node (lf 4362477585) (lf 6789194529629104635916) (lf 4362477585) (lf 4362477585)) (lf 15101305037) (lf 3391835) (lf 1080949679992455196)) (node (node (lf 4362575901) (lf 1153055656032239652) (lf 4362575901) (lf 4362575901)) (lf 860233) (lf 85766403702812) (lf 9298059827641410191404))) (node (node (node (lf 1777849) (lf 123151745450038) (lf 1777849) (lf 1777849)) (node (lf 128107668906183) (lf 9002983993249698086980) (lf 128107668906183) (lf 128107668906183)) (lf 7986896951) (lf 1080976068271767619)) (node (node (lf 128654404575394) (lf 8560027915313891016712) (lf 128654404575394) (lf 128654404575394)) (lf 123709085556937) (lf 3440941) (lf 109955995058192)) (node (node (lf 31339638464533) (lf 8707800028486463782924) (lf 31339638464533) (lf 31339638464533)) (lf 123709823844560) (lf 3252619) (lf 7527136358968959959068)) (node (node (lf 16980091053) (lf 8560262118987189125158) (lf 16980091053) (lf 16980091053)) (lf 68726792233005) (lf 1134996726765027356) (lf 105557411676206)))) (node (node (node (node (lf 11074183301) (lf 131948912230446) (lf 11074183301) (lf 11074183301)) (node (lf 680003) (lf 1153030368069730352) (lf 680003) (lf 680003)) (lf 1974511) (lf 98966985687092)) (node (node (lf 1351843) (lf 105558888316992) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 9003056057440805912656) (lf 44535388872717) (lf 44535388872717)) (lf 14020088513050675347548) (lf 1135039058432458864)) (node (node (lf 8707709976289488486564) (lf 7674728314962298044424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48934106603593) (lf 3375425) (lf 1008918473160097808)) (node (node (lf 35737953558581) (lf 6789149506826970382372) (lf 35737953558581) (lf 35737953558581)) (lf 7047258181) (lf 10939121680) (lf 1080949679992782876))) (node (node (node (lf 112710479093893) (lf 9298059832039456702516) (lf 112710479093893) (lf 112710479093893)) (node (lf 12027736542807803314182) (lf 1153055656837546032) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507057856721) (lf 900825483422752832)) (node (node (lf 1368226) (lf 1135019264605585484) (lf 1368226) (lf 1368226)) (node (lf 8707800064226900869260) (lf 9076897090125446414440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2015470) (lf 94561624227856)) (node (node (lf 4362477615) (lf 9076897037348888281096) (lf 4362477615) (lf 4362477615)) (lf 14765670602) (lf 3539277) (lf 7379472334386467536924)) (node (node (lf 516147) (lf 9002839860469435924516) (lf 516147) (lf 516147)) (lf 15638257863) (lf 123151745310736) (lf 864785690750533676))) (node (node (node (lf 46732801187861) (lf 1008911876090232886) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535120437257) (lf 9076897063737167347768) (lf 44535120437257) (lf 44535120437257)) (lf 8389566517) (lf 109964249694280)) (node (node (lf 7046832165) (lf 936856480001851419) (lf 7046832165) (lf 7046832165)) (lf 53331750395921) (lf 3547567) (lf 131948911902736)) (node (node (lf 132504104607917) (lf 7969786150348663422988) (lf 132504104607917) (lf 132504104607917)) (lf 14832738461) (lf 3408225) (lf 7379508363183486566428)) (node (node (lf 8389107765) (lf 8560081975002093977638) (lf 8389107765) (lf 8389107765)) (lf 131957033582820) (lf 900827138327379996) (lf 1008900880974118956))) (node (node (node (lf 118759605043336) (lf 131948912230454) (lf 118759605043336) (lf 118759605043336)) (node (lf 114912455598217) (lf 1153049061109858372) (lf 114912455598217) (lf 114912455598217)) (lf 7986913369) (lf 5772050499)) (node (node (lf 59926672416781) (lf 6789149491433807593480) (lf 59926672416781) (lf 59926672416781)) (lf 16242073794) (lf 3359023) (lf 123151745204240)) (node (node (lf 93091568025198314593337380) (lf 9002983962463372509196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 106994141370981130044981282) (lf 3449251) (lf 8855301932278463594524)) (node (node (lf 4228309039) (lf 9076861025044543668262) (lf 4228309039) (lf 4228309039)) (lf 132507057823917) (lf 864785697394393132) (lf 138546787041326))))))
set_option maxRecDepth 524288 in
private def p16756 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2006c00d1502005c5898031157a0a0c55a807900b600345408b13157a0b0c4c28017006209fc5528283156a01cc52d8b2b00a60da404289d3076a02cc08a8089141a1ad2006c00d00e6296a006cb2b13a6003455e80d7057d003600a8b2d048a0a2414383ab156a2a9405980b5022e05cc4c2829f001a01b44cb400d801a0c0c00780610a592cb6018801513a601cc52d8b2b81c60324593cabd09cb03044ff406189ca02140304b13802e0a1401842c380260b0c4e98117082601240228b0780ca07c419ec35f01190b0e06682bf817e27fa03cc997091e01e452d422d857e0cf4161400f801e08b2582c38b08152c0619183270e4910e621c84f0845b0c0c1164afd802e2bd61d4823695e30ef41f04adf802600c22cac5951376267c06989aa95bb0d7c04543c5878a090a569c4d3042d2b361ad808a8fab10dc1f145958b2a035c074899c8b2b26cc06789a4878f0f1c06243cd879a090a2c5c3bf048515fe24d8acc8aef078c593457583c62b7a23fc47d08fd15ae24d8b068acf2c14581456587522c4a2adc35f0fa9129e24d84a6810f0204043422d843208b2117c219045d155e0cf8ad28aab126c56e452b89362bd2251c49b0945129624d84a48a2f14ac28b44ef8a5613ba2a0c5670ac914f62b3853c8003156c000453b8aea14ea284c57f0a11135e2c584d68a6f162c29b433b8b2a0cea286c5950a19146e2bb854086ff15ac1bf433b8aaa0cea26bc5570675072628d81c88003135c0004ad189520eb45964393872610324e2c221160103de05180f6816f027c05b40b5813e02d2058c09f016102ce04f80b2846b088411a423b844208ea0b8c0a502e10bfe11382fe815f027c05749b983ca2b4211bc221046d043e051810e9343088457e412586ba2bc2090c121039a049213cc27907d3088c59541cb839601cc1f448f3852e0b021f4c3e900ea072e0e588f301b2268405fc0a1017d156614b82d48a8b162c2a243e98ab22712087c3e9021d15660e5848f1371153e19d854f0afe1562121c22304852cee14b833e939b131c1bd45198b2a14640e449cb899208524e4c1ef031d271e1df822304f6090a0e5c9c7167623cc03981ca935f0e9c21b84f08473088411c41cb9372072c14489c50182268406789af091a121c4e689c91396111c1d383bd07bd2cf60f58088839701d459e89c5139612341de81ca967b01d424389c49677271c06089a101a226bc06a89b9139a111c10681669673115c0e842b9888e10e425e42af85720abc19f410f821e03da138c3bf04e22cc259bc3bf044609dc1214b35887a0f7a599cb170815072e0e589c896630ea41f04119823204340e84b2f88f60f0c5814b2d881a2c5e1c9846884e7088c1398b16959f08845674b2b8792090a594c0130091072e1d383e083230e641c68242831b06440e5818c88e70bd41bd446d883e12da13ec27d07520f72209c09f003602ba207c473070a11b21c1c4130706103a593c49b06a200e458383f7164b041c591c58f09f315d427c44fd8a5613f2590c0ef0261162609885890b161402506ca0d06ed2c7e227846e815707240558586818702840614b1d86ae0dda58dc377149b0cf416a4a0d84420d5c11d4a0586b60dda28ec1c90a561472288c57f0a2125d6168833e89172814506423f843608fa119c221046512264ba848b091229424baca5f091e2ae22c2c057009a25d223fc48108fe2932298c5310de61174375453188be118439544e18a6216142704b19860e16342a3c57f0a8d2c5e00b8238962b0e7422a833e96270a041ee44f187760f7a229c45308d102ae2ca85188137026c27880aa962307f4102457d8b1a125426cc4d90af92c3e1a3849e8943126c2504b0d809a015c02a895c893f126c24f4b0b8936077c2504b0988a20cfa583c1e307ee1292582c4cb09760f0c0f6835909660f9c5174acd86a20fc45664b03899612f2519c35d096528be25884b3089e0eb41ce4a0d9452281c2438a32940b28345028485145d2836247848314192c061d4823284eb112413a83e2818302841e080c095ff0f241e54afd876a008c11b456d8892059a1e5c44f08f50af61ab829705de0af2061c3cb0185031605080c485ef0bdc1bb44ed86b613b21d0c1ed04290e7e1cf83a1085d13962b684e48a17113c23444df89be142a2a5c5950a9513d62c584f495f7152c2ca85868aa3159c2a84af989b2153a297c35f03d6023a278c52f0ab613c2021c35f00852bde1b081f9011d2bd622f81df09452bce1e980a9136515ce1f3840c87cb14242bf858c87c70f8c1c083e489b7136c2b94add83c22b72576c1dd15d92b260d98ac88fab00fc0474717814602940e846c38d861c5c0a887d495e307dc20484b495df0f4c2164ad189362b42576c49b06aa117c2514ad383f62b4a273c58b09cd2bae56c82048faf07640ea87d695d30894113833e95cf0c8417e830a95cb0bf41894ae3808202b40914ae18ae210ba56fc3f3020d2b761aa83f309491b0e0a9815d0d852b6e24d81ad08be08142508ad99596148256bc1f100ca023256ac131038a065a569c16d032d2b461aa84a2959f0ec411c452989be14a2282c5750a0915be098856f09ff165427f4acd885612942b8c5711597162c2c44ac983ce083a563c1ef023d010e02184ed83ea023a26ec4dd09d92b161c9838b08f5) (q (ReplayFast.packedGroup 6 0x10861dd8bc487f310841fc499d82ae056c45448ef91de26cc4ff891091df23bc06c80e513392f3e25d84bd078628ba5e6c1570282201a477c8ef019a23f21fcc42308c9039e07380eb01a227a214cc3f905320e725e5c24b124d2e165c2811c979307bc034803d01112f1e27883df178b0ef425f4bc3817206a44ec48fb91f6242225cc3df09e20ef425c4bc185fe0cfa5dfc3bd08f60e141ef4bab83522eaa47dc8fb019a24ea5dec12b038a064a56ac4bd0976105423a8ad4977707642514bb9883e12fa5a1c1ef1686061a517cae9145d105e22d8bac81e703cc20b8130976f09c41164a33880228ca5dac415176711d425f4bb181ea07425d3c50d09fe02e40d28ba6975f00c403f419582d61462094c1c5025206525d6c0ad00ce06325d5c0bf13b12ea628b8592974f24f40e2812a831311a40c441238246110c08e4ba586c60cfa5d1c46903150f6e1ed844c97431a5434b839c87db0fcc3ed429985320fb25cfc47916552e7600e8294973705140a887ae97332b2c5c3408f811e023400c8048972f03940e54b9582de07425bec385070211ea0c7cb43031d2dee1128b7c825b07140964b5982ba05443f3441d87ee10725aac3f105c22b84013c3f116a9005601380b3002a0a525a1c1cf0245107601c81068837106c20e839c95cb07c404640918762024256dc36515c9293e0a28b7a820b06bc082400b84a6002a160c357058128e60f68b588913078c5a1448586b228e2241c1d915b511f6244847d090a120c5274b7186c22dc257ec28515f92e4e25e84bb078611ea048c23306be0242506c1f514192e4626484bc971f0d5c1778374971b051c5884b8b899e0e82572c31d15c92e2620f84bc970f07641db42c1852e0bbc16042b785e223ca156c3271115066e15682b7067d06660cd81bf03312cce1d68b32970b10140234b83874a2cd21d7c3af04652e0608b804496ff0d540f284a496fb088c16a4b7996f22dec360813d0e1d2dee09c81470d992de635d86df02a61b52158c3af056208ca1c5c38b08212dde288852288cf2bdc00c8b6488cb1194233839c81830e341c0846e81230ec40608239007e02425bac5d9012a16a25b9ca6b126209345434b7183f212c2057c351015e2d0a5a0c36116812d961b08b6496df075409c8b6e96d30d845b44b5783e22d5a2b5c34509c215aa5b7c0ef020d2db60d681a710512dae1758b2a95af0d6c56b4b6980ca2d925b3c35909860dea5b2c1f901192c9e1ac8b26820b117c0f183f3094216342c7850909f204125b1c4cb16b52d86019808896bf0d1c295452d88be14b22bbc0ef027615da5aec2ef06ed01ee1ad81eb011a132c03d821296b7079c51ac1b304250ffe1ff858c829f0f4c0a78a3496b31314109418383b602a40d7818296af019404444ef83c20c3c23184ef0b262d0a5aac35109492bce0a78af296a7115417f4b518afa26e25a7c0b9025505d60ba8086969b0d6c23949cd85f20d5c4e64b4b85520cd41b54105829e02a408281c502fd2d2627d84dd010d2d1e1a1832706d52d16077813d020d2d0e1fb8351094d2d060fc84b2967f0d442b54b2d852e0aea595c32108ba1252189c2fd06420c4a593c4cd08e50ffe2a3830a86ff11e40cb400180020dfa1fcc3ff07f20e72589c2f506f92b3e2bc8496958315042c04abd82be272a55ac0b913d12a9628684790aad2a4e57584a28a93060426fc4df0a912a06231899694b7081456c84a485870b0c1524a0d86b6283251cc4c306f12836276808d0032001a03dc07b06f1265e0ef899693ff032c4ef49d389de15224cbc1810a121634251498587a6056c217496995c2127a49ec0b9032914b623088b08a370f4c52944f385c215fa272c45d08be20ea271c5050a2513862c8854106d50fae1a6852a87cb0f940c043b9899608521dbc34d08ba128a1dac45d13710c3e0ed834b00760c0e02f808685d713642c642c38a7a164215fc58d09b21262057c58f0a760aa200fc01f015d0a264b4897d091a260a141c35b011d07260988505039108fe28c84f3020d009e1da802301650036006893d047e27fc01380d91579009e11f89ff001a24f401380cb13a5009e01383ab050610e451c4283847e27fc00680d1127909f62a6830e84f7007411a4275876a008c11d423f878e009a0c2c3eb01ed04561da8023047103060108ace809f0b3c19f402988920f8a013cac1001a24f40148115157a061401389850036274c06584e4805b0f041d583e0804f045455e8009001a24f406089ff0196274c0118a81009e03044ff83ab005a2a4c1dc800d127a009c11f404f801a013449e402d801a24f4016804f05962a92016c00d127a009c01683bf09c6146c1658aa5053e0bac21283de822b003408a893c830b06144e983ab048a003449e8275147203444ff83c107c109d6122800d127a0f8c13a84491526094c5524185801a24f407280cb01ba2af44ff8a39078206145498275801a24f413882751502097c5524185801a24f4129824d154a2a04224827c8053003449e8029157a045606c82be8053003449e8029147203044ff80cb01aa274c52d83ab016a02cc08a810b030a0742014c00d127a0344272400b876e00a4005804f047f09ec11f427f8702031213dc4e1005900360068a3900e6296c07480cf164d01e61da80b480c3005c11a400f84f6) (ReplayFast.packedGroup 6 0xf24121811300d2132405f847b08aa09dc21e819b079211ec2278243017a005413c807700db01b44ec89df01da23f2036c06d1222035c485406d81b203545034015852a00540368073031909de226802504ee271c02280bd00360b3c580809907b30c8c193889e859f277448780cb1361044e1fe83da804b2edc226400b859e07bc38b800b017e107c25f806909822dec2648b7d000e02b403387bf16fa08cc23a819d00e62bc4012844d02260fbc0e8816b07b2257c37a86ad0e121c4447283b492bf02543b487810ef2239422e8b0e87b3025c04c86a7027e26aa167c00b083e130425f8ac516fa1044226842107c1002e0348367001607bc38b841f097e13041b18b7b158a2df416783d900ee001c3dfc50b17590f660f78717083e2dec00380ad005e0a4c146843d003a0482167c2cf1629002e034804b083e12fc1b384c106c62dec2648ac516fa104422683d9017a11ec1cd8455009e001c017895f001601dc51689ff012e1efc36a49ff8d5627fc3534a2d812a0264473877785be1dda4afc36911ce2c023dfc4c9017a13044ff87be801728645168a2112be002c487499d87562bc248bc13b100902f605e8916927b07c438b8006922f245c3d5814d0da902f60ab80bc8fef0e341c084688313027c052839b07120622195c95f020226c2156c32b0559112e0ff893c87670d1c1a28343117d02be0c5844f015d02f609f814b0d7502be1d98ba2811f0fdc0f180ae80d3107c25f81f10e2e1fdc04c8b5712ce00f40f88bfb011e0d0420f84bf018611d438b84c116ae2b144b38b7d00662ca407b801b172a074423d846902d610841e48069149a067416b844b133a1be438186d30d7e126c0ec81fd027e0fdc07780bc933b07ec0cb850f1596267409f88ee933b1b845c386d88fef07c45fd841f097e1c5c3fb8bc912cf001c42dc399071e11ea3fbc4bf018611d40f887170982132404787bf16ae2b145be8049165203dc002801b172a07441ce846902d610841e48069149a067422588e50fee06dc0cb850d0af223bc42d8917828204dc36048e58b0e163428684d9032e07fc42dc80b10062e7c40247f78fee23bc0a681410f551fde38883b70e111efe3fb88630dea216c2bb87be91932bec56d441387320e1c237412f81722802044c06f0e661b740a186ef097611d425e84150dfe06840b681ff017224f42898505025d007e209801f011115ce1d285728a07140c5fa88548a07117c5f944b986620742037c4b9097612f420a83c300de2324486899d0a0611ec22b88e503e22fb40da8a0e91cb1c5c0e888e5030924360fc8717173501be037816691cb001c2c2c03d00c60222281c4a70d3a1a5c5f2864e80df12e40f58213036612ec0f58213097a0cc40e88185023201bc04444b98a06161425d84bd07860f1c47d85ed11ca267423d8007070a12e44868073036a02b4477490d8b0a140c47d85ed11ca267425d84bd078611ec2278007175a2fb450748e7961a239c028890c91cb16140b3464b8c96014c02b88e48c97259c02689168bdb17b4049864a91f717c4049864e8b0b2d6c2c244e3817204bc27181988b0b140c25d81e9042612f410a80c3066204640e88b9300e6042c1c282cd097223ec02b8b970b0926ae4778bd70239140e5ec8c0716b2140c25d84bd030a0f0c0b2847b070a115c0e881f3036a02c46048bed015226aa604c763012620d2603cbd903da058c10a4c0587a606bc4dd4bd997b222a45ec84bb097a140c27383c302d22d641f98ac508f628ec1c2840c91531e9404988aa8a071f34049874489cf22a404987a28663115c0b841c982da077404080ef03fe04c40e485010a060cc427384f50a22021c0818177032d2f665ec8b5b097a058c1e3821700e62e4c1c284b9016223ba601c49f0ae315c44c2430383ba0d3c181412d817206a4096893c807f0d7c031803e980307640cf83eb17ff2b645884bfd87a62d52250c3f30941022e1f98482807f00fc0454be583b213ca58ac3c9162923260f582148943117c25043ed87da23243f483f511b50fb65f283f107d92f965f287e697f71c5c2adc35f0ab619c25fcc1f703a12fde16684bc979f11e4190849487f71c5c25983fb179d2fd623088d297e711744254bd78026011a479c1e90429060602f8461030110061ae8401052e23ca099c4c1171104be09981c1025d2a060548bd680f30d5402f8a808047008c03c4bf189d214240be4bef874e11aa5f6cbed105606ac42f4bed8342069441a4beb803600640c34be983aa041a5f3c0050089242606b890897cb0fdc4634be387560e9c0c6442f87aa0b9c2174b5996b21f340aa88a88b07145c2c14be183c605541f98575164612825efca09135604044ab4bdd830e0ecc0594109964604225edc019003606325ecc14d02b61f9a15bc35d08020ada5cdc36116822f3c1f384bc8ce32ba4003433988ba0ce2297c6710cea001a253cae906be19d21d9c1870766062a034c1f100d2063400d80888673078c0838b23094d02ee5cd80bb100d08fe019852e817b041c11f84fb067214f415440bb828a04ec3e64001817a02ec0004bd7806a2f56077810291e723cc15d801d00892f4e2648b5a97a3107c14b82f1097e0fa416a4bc588f612fa5d5c1e309122c8c20e49ff81722eaa071c0e313bd23b647f88ed01c6240a4d9c4c91711))) (q (q (ReplayFast.packedGroup 6 0xe1c002839900fa06cc317846b018a02d422f842901520b543054429936e269c06888f8825f04bc30d4301831a016c5b281ed099e17c41808a350c5d063621485f107320e1c1c7828b00b6001424f869d010a1a3c03b863908f611e42538ac90d0611a422e818d1702261a253c69d070e0e64317846b08be068c52f449f8b821314037443781720f4c4ef442980b62d940f5808d06be24641ca8387094e0d0434e868307320e3c5d0845d093e163c26d85c105c226121bac1d915250ad60ef8aeb07d50a2e145805b0d060ad4317805f16ca17c215acb6906ea0ad2145c05b0d060e1c1cc846905150dd62e085f111f606cc317830180be1a0a167c8fb0b810ad61c783990d1e18e423d80c508f206a44f780b90c350a2e31c838f07320884347847b064211e455c8995060a29e2113c36115d1089622e86828167089414582fb0166089c1be4225844a0ddc17a828a844b089414580b304460df421b8a4c844b0e1c04d865f06b219ac22e839908d20d5c32d835b0bbe001411285af008e00dc4c4428b81660e3c1c383de85130d642618374845f08bc026805512c108be489805111d105de166837c8167026c0bb85af0166190404985df06b62ba20bbc22304420bcc145411387e20c02059c38f070e0014089817709a62b4c0af837d0166031417d803101ad05de0898387000a0e64302837d0cc60b3c023837904260d6415a81e903ce1c8423881770d4619f42e685fb0c2a00dc1fa828882ef0e1c00280b70852088411789d514ba05dc3144663971e1816302860f86ae2d72302c4d10226026c1ca838704460e64110840b044a0a2c333866b0cb60fc4234865f08ba296455d848f156510a6214867907ee183a214c3f107e61812089c09b072a0e1c11183990442044c145837d09a2134c106866b0cce0ddc1ab865f08d2196c205845d07e22a8c51b84291575044e179809b071e0e1c00281b3016a0314039866302260c8432f42b5872a0e1c15a891087bb28744d6810112b50e2e1ad8378848b0d641ba409b800a0914018809a85ab07a455e417981f625f204dc22104460b5415d8245071e0e1c1ee822104460b5404d82bb088a05e215dc2bb04ae09b41318a6485ab026c1c5895f088a243c16a495f8442088c0bc490f844608844af88f184920954491409b91e2243a008c01101350b56111822105a924661ca838f070e0e645d0867507e21a721c5c387071e091448c822104460e2c1ee893492330e1c1c782450446259c124891892cf08841118245071e0e1c48e892104aa0f74491495f923a2526130892a923309841ee892a92230d64205490f8446088448789211252091c497490f84460884487825304be298a487c223044229a41268a8492170e1c1cc8468844f10dc5bd4225844a089c47ec371067d23c64788223044223f247fc265179523f647e891d049e247a47ec25b0492249a478c26311e123de1aa82c316fd23d61ef828a86df0dbc57448f184460884134825714c123b60098b9c894b078c1f98347094922d61e983d7116920be5b68859034620ba473c0fd12911c865ad806a8a9f153c39b83f70e41153e1fa83f30e450e8e1ab8472842b07a40af821481370e8c04d41798a9e239c496417782ee05e44cd48e794ce098c547454f8a9e24e41268a7a8a9f092412b89248633153c18c430195322a8c1808a6c845f239c561409b813608ba473cab706022a0a472c1ed095d1266179837686770f4c0d48498853715f45dd41bd864e11741a8849b05fa0d945a3855d0abe151456583070946127c0de829b06751efe0a982048b0307b42678a3288ab067c102444d8aa216021ffc3eb08c60ffa167c1eb042508c611882ce8823248412e8934880b078c251439d8172279214cc01d046d03d61ce80f505310ff615d82d592420b5449a43db8702090a08fc09f023d033e1328a6880db033c03642bb857629cc1268a8a823f028c08f438b8576248416ac24b12510aee12c826514c50ab65ed804884ef03f407d897681d30eb458b841081cf0d241a283430f15034e4738b0d00a6016447140cf81ce033c06980e911fd033e0738903019e246213ac34906861ac211dc35d057505be0b78bc0846308c448080c711e908c606e80d1134502be25f80af12cd066e1c483970821063e1c0838a81c30fa425f40af87360e4423d4069868e0d241a1879a809f2a1454b8259125d002e1b380690982002c1788363083e0b1c012c4bf16a60cfa00ac6f5012a1da2005c00b088e110c26084c9002a107c5bd8161009e07bc38b8025097e02fc0c78067031a02bc5be845281af038406b819b019a039447640d781c203b406b88ec833723c406c899e81c3066c11880c901c223b2118c9e9019624620cdc9bb134a035447b406780ce001a0c7cb7b02c2013c039807702260ab404c8b008227044c0c780cd01ca24020c7c8f501b2268a089c9cf126a032c4fb404f83de1c5c0568006804b107c16a8297097e0584012804f089e0ec4234404f84ea013c5be823a809f07bc00e8021031d00960f78717083e2dec147802f000d005620f84bf001601a42608015099205845e881ef0e2e107c2218b7b004a08c4003402583de1c5c089822c802b0d9c1b18b53009d002e20f800b052e0b545bd801503de101438b8025022701040034015883e002c14b82d5097e) (ReplayFast.packedGroup 6 0xc02280a1013e0144007822f12c226d44f08053144a01640668a3080b3000c1438030801f1c5c0f58003008a0e5c1c4840d0336016402982f101a6000c0cd8397071210340bd800f013e072c050812713b505ee04f81cb0142276c2ac8431024f0334511405985e2027c4a2871703d6079c1c480030736034c02c855904e6256403584711282258c182817b0c490166219896480a31c5c0f381eb0a5e000c02283970712156c206819b05e2034c02884330305014602c80a100a2254409389788ab701640288977059a028402889551302049e0938619012a173a297c003008a0e241cd846b0ab616542b3805100b2260c4bb82f50a5d16561cb8389081a066c1d1c4d30745159e2ad8389073611ac001804512c228dc029852f094e289401c803505f217822adc389073611ac0018045072e1094206855b12c228dc25380350ba2117c2fb455b872e0e24212840d073611ac0288155094e260a2a7c0a3014a07a40e8452f8c62117c34f452d8b92117c2d04525881207dc08f451b83da1c5a28ac0dd018e2412141c357050513960f480030146027c0af8b85023d12d62c7859309f214a45f481c1040912c60a8815d0c19127e0fc8716867b000c022833d0091107624f841d0c65127e22f849e894f17f422f8610893f1184344441d88ba18921ffc54f0d8a1b341f886ce8717150428a430b91e22472046c30b1106023443080990e010c2e185838b15ae20b420e887886170c2c443863b07cd0c2e43c808d10c20d3418d8ad7105a0ffc23a841d097503d607a84ba85070bbc1bd408d8c7602341858882811b07ac1ad828300320232185c70103d618ec43c887f06860c741b2830b0abe0dac16f855b10e50c2e565854510f221fc18e83430c760c2c44383eb105a2c1c4398b3f0f8a2f24003430b90f221fc17e8b6916ca20b402d84610615119e26584ba883b18ec26184cb110e21840ec834d08c60fac0d6858d0b1e151c27c887f15ce017c3b8838f0f8a1c040038151007e0dd443981c10839119626181f30961106e1ac84bb01ea12f21ffc45f035a0a6a1fcc02f000d006600c800687cf119c00340f5878612cc1f38a2e800b001407a4067800a019a1d0c00512790e6600283f8872b001420d438f800a28321c3c00508c90dbe0028566800f0014003435f83fa1414292820485430d341ff429f853e0a843da83f10f750a861fb83f310890a7e42387bd07ea215a0e7c43d0819073629684e5107d038e0e781cd030d037e06f80e312e60a744b540e385420a8c53440df953225f414f8a7481b7151c29c40af898a12f2038c59500e2036c06f80c713d101c605780c901c50016038800486830d1c295832309c106562c3819503a10cbe1a382e389c21292113c10101f62892111c25104d62472110c0dd018e037c48140af93b203345034071815e01c20c1c073042d02de26283a080e301c405b818284230bbc5b3418380e20e3c1c3822304420b3403a832f07be0a3a089c1e9077102de1b78182816707b4262821080e301c41668340813707ac1074071816601c404d80b705c60b341af809b0cb6199c1ca83870442089c485866b0816044c32f40b7813602cc03880b706bf177c04a85ae86830e3c1c38223044223d2172c1d9004d0b8e17185c705ca199a171c2e905c616ba167c259123d0a2e29d8562815f107c002c005015d08960d6845f08ea0a6a0c6c00b1711060e42d84ba825f275c51f80c7140102de1af8ae880e3060c32780710be2170405b806f025e0a2c57b412f871e02dc06286390d061a74485845d025d02de0c1864f0992170434180050d2e02dc297834b05c2063434e891908ba300a0c6c183098a193a05bc6970306193c03885f1071e0e1c0028b07008618bc30580b707be0e641068af2830708040c18227059d060e34e81d915d20d040c184a30b1a151c0c6868315ce1a3a0c1c1830c5e0804112869d16d20b3a0c1c68303061a74231834d031a06b44cb816d0c71060e113818288272dc422184b486030d3c2308ae6830705cc0c680050c72216c341841300d611844cc84790d1d02d60fb8403095d01c60388083000a01ac0c180710c5e06341c78387000a02d406283010826263c4c680c713150c0623086828307186c038862f01060e3c1c380050306057c05a80c50b822f9c30580a9006a250c05c86388307060c106849e8307060c34e84c506010e661cc8387071e0e545d083df01523012180c301093f01c40444301860204d40c1869d0c3601c431781dd031a057c2c085c10c1619d4540803506a62d22180c2170306131434e418380e20e1c1cc849d08d618bc22f835503ba0634295858d0b22142426e80870306083c0f4860b006a17020c1c0710c5e0e541c783870732060c305815f17420f7c0d7851a830701c4317818d030501c634181b30d1e0c84180863910b606a423c807114a10c060c6863910b611e40d48992851700142c084cf0092100c5a0418d851601dc2e0818d0c9e0a2c18d805b060218bc47d8b6515ca1a74341834108ba18e40d8868f08f20a6a180c5c1031a016c0b9838f073223ec5b2868f0c7211ec23c84a6831b063414583010d3a0e1c1cc8bd30c5e11ac22f85fb093e181626482168bf718bc31c838f070e00140af861b018a182c05b80a90172269a2e6c1a9017227ba24fc69d071e)) (q (ReplayFast.packedGroup 6 0x1562001c00301e9006600180188143000c1fc409f8006106a002c0030009019e001806680e3000c1cc406b80060e52032c0030ce101460018386808b000c1c7400f80060dba003c0070007003c18281010142027c05180710736000c028804517de019420e8a0a80cb06c400740458e2e011400740038e2e003c001804583de01aa001c003001e0c1408080a1013e028c038839b0b422fbc0d5852d1415000e38b8429001e0c1405181010006027c25581f903e607dc2d080450b3606ac5ef400f8202028404f80a300e20e6c00782090b52014432a806503ea07c42ff82af0191019600780a30006029406380650202028404f80a300e2003c10485a900a2195406385ff055e0e6c064c62117de02a40cd89b6818f0404050809f014601c4063811e801f0404050809f014601c41c88389001e032408e85a88193028c00781010142027c03883910712032408ec4e507bd0326051800f00a2062402886550146003c07c84a70202028404f8071073618845f7819b035e03244df40c788520e441c48b34801f0404001800f0bfe01142d485d9029a00d420440a3885204041c883890006028c04f811d036a0cf40938b83088a0f84563812f008a031c142822d06c217fc2d482730c8605344ac8961053a25721b0c429067a0e445c181b5013e04040518ac700d5031e09781b5013e0404051839108520cf45c18ac7023a01ac0018045020217fc2d485d9029a031a097c1b516d204ba19ec09f014204041b08305074101ae19e806a86c3047408080a1013e185c1b083a180e623ba1b0c137094d06d60da811d82020472182c14b094d0bee17d837c8193040405089e30192282a0cdc45f0c4101ae0cd82010866165c035809706c1066e1008051033501960328bdc84e717fc2ec803b0c8505a61fb8b25167d046e1a384e107d5040608d8b89020104be1c4839b067a019423483048237040421d846a820304bc080813502361a7c0b486510132024c34a85f315ae18c431d827303f60ad4342420983d61c5a08dc11b020205a432a812f02ca026428a840c8337066c20941698a9e058a08dc169025e040408d80930a2a082208dc1690a2a0e840b4812f082617640f2846b026a029420a84f30e2e190c08c811b058111ae1c8839b17890f960d681d909062c2c0df83e482d305a41d0c717041610a2103c32d093104be1038717025e170c08085c908d616a409a800308de166c1f98433074216842d281fb090511be080846b03ea10ca235c46b04161c5a235c46b03ce084a235c5a1025e170c1c8838907be0f4c0d78a56825f0404237815f0b36081c09785a1015216841c4839b013e11ac29681af137d04be237810103ce04ba103c46f040e1c5a19ec1f100ca0cf45ab446f88de167a2adc1ad06e911be08084330b5207f42e4813502c2010c2d883510b9206c41ba845d0b690d8659385bc8203028c052810100d62c9c02885bd0b520e241cd806b012e165c5b4846f06c112a622084a916650a1e1438ade8a5f0d1c22f857d0a55089e113895c896307fc258430180be0c02292c25711e1146e12e88fe893f130425e4431886215ca1f3c49f07cd13460468770813b07fc56a4001813a0002096c1ff025912c609f8ba6800b0e5400244a183b61282045c153011504a60ff812887f707dc1fd40f5898a03d4057441b8986106a253c4a709621344253871703d207d428d44338b52165c0cd84328a37173c30b809703361862268c4d1094d14560fa871689a3153c09f81410b5112c605180a517f10dfe0d1837e894f04d400782af0b3511c6196837c823b153c007406b80a2127c28d811d0b52165c38b81f703e601ac2618433812e16f2035c003008a165c0b28965010a01ac4c84051893e014428d84138bda02645ba436183f20d8420944098142027c4a2894d0192255a157c157029a17fa028c49f00a105ee01c8b6e823b000c09a811d02f614940234051881213441578b27023a0d641c883890006059c1ef805106e60cb401880d280a3000c24c803100a110261ac839b06f60bfc163833e823b028c04f8135081205ec0fb811c8813028c04f81ed023a003a157c003008a011c204839b052e0bbc11d82ff055d10360cd8698831307bc0c44397898e12ea139c1ad034e187a0cdc19b098e10a20cdc4330412024c1398397071210341c8839b08f6066c2cd85c30b7211e41f9800c8867082404982730e2e07bc0cd85b90a5a168423c89b91752155a214c391073611ec25d4305814a027c4e440c7806a031a139c20901261722117c4c7171108262fb85d5034e17a423c85e5039f0d3422e83210535066e2d280930ba9060e2618b7082f705ec258859b02a6170a0bdc5a90ca205542ff40ab81de02aa097c1b30311003e05180a5001e04060f681d0801f1c5c0f581e7025e003c20e8389073611ac001809f008a0402097c0a3014a04bc0f381d0825f05ec05180a503a208241c480a10736027c23584a7025d05ee1c8838902f618141ef417b8142027c038412787220e241ef4101824e040407f89b6824f252c07e8962818f028404f894d11c6032c4a24059885214544f180cb1229003e38b81e7001e0164104859b0b420e241cd809f08d602a429689d680b316840d78217072e0e24050809f00e2073c4de89eb018e2822028c0a1013e23ba007c71703d6) (ReplayFast.packedGroup 6 0x11d41cb872e80b7143427f81fb027e02e45de400b8016016c04a8097069202042d585a70b7611e41918365033604040bd85ca80b70244093869b0d0206ac32681ed098a084c0d9862d00b618da0d5c0910355016e005834f03ba05b423081a300be152402d41bd8832127a0d5c00b012616fa093c0910d1a049c31b419b80160d5424d8081043e086c10e8318824f002c0f28091024e161c1db8680824f11e4048821f0436152c18a83210d01016e0058219043e017c186400b8122016c340800b06421a3208fc4d500dd016e0058323064e19fa005c00b00b6047c1f38692823f02443468347024e192433f811f08ba0bdc2a3862b0b1a2c1c587822d0cde0fc416a8690824f049c33f4153897612fc20f84d4825f2cfc09c8bfe80b717ac005c091043e086c00585ef06ca175c188805b0aa6070c0e3851708f206a40cb405b8016054c2ed805b012217bc1b2812f093617e40bdc4c5147201dc4704153801616640058091013217ba02dc00b012217bc1a185e6801700fc1f3805b04de06ac0bd815306ca06f42d585b303360b742e28b8900162ee411285a28337086410e836b0ad6157c0cd859c837b0d941378219043a026432282df06d615ac2af8601033714dc0fa8b61054d054e0bd805b0122054c340417b8356016c13780910432087459e803302f619cc0cd82ab07ee0a24304419b8122089c340417b83562cf402d826f0412066c2d981bd05ba05ea0cdc26f0936066c13982e9136619da139c365167a086410d812f000e007446f82cb11b9066e1b28b3d0066086410e819a84130d940198219043e086c10e85b70cda0b7c139419b85be066a0d5c063000d016e0488219043e086c2e5867b0d360d941a281ab00b61a2c18482090a8506ae048869b04f62cf40d5427b81221a6c1a2836505be086410f821b043a00cc139c2a7041214d2137c091068e0d4433942278a72151c08f41ab8132195a0cdc36b05160a9a0a9c091024e193206dc0b903310246048822701b601ec2f540db812201ec0488153001e089c0d58273033617742fc82831366178c2fa83f101b6118c5b185d2844f09cc0cd827b0cc20ca413d827d04e60d3c10c821f044e09ba13ec09104e6017c5b1862a84df09ec048819b0cc2054c10c821b0a6609bc4d983d50d2109ee0d58091160609ec18d817684f70244139821b069e066c10c821f1606119c0708475062a15342a28309059a06ac0a9819b0432086c1bd8a6106ae021413d896c8413152c18841ab899602420a9c09109960b5c0a9837b03360df418d827306b20d6c33482090bb9054e16b837b06ae02440d589b302a616ca0d5c2d905b602440bdc9b30b890246048817b055e195a0bdc273012219240cd863f063e16ac117865305ce047c0d5817a84e7024413986468203087c10d810084e7003c5b186270d16103c22f867f03361974192821b01c22a3431a80770346291a0bdc21904360a720a9c2db05ce19da08fc219043e047a097c21f043609ca048c12f02f609f40a9867b16ce0b5c048415382f604bc0a9866d0652049a13ec17b025e178c04985b282f705ec18d860e82f7183c152815302f60f444e6819b0432086c0708077042218f40d38a4104fa2912152c19b01c2028c0cd80e1093a054c0bd83d1139a086410d860f05de108c15282e714c2159454340e185a6038213ec4210ac905ee17789cd06ae0ddc5b3830482a7066c0a985dd012616b20a9c19b025e19644e6866500860f9c58386030cd21f5c311815308be0fcc25081ad07ca12d402d803315b900fe01f8006825f04bc19e8687033609f4164848502f50cf613e84c716250bde10c821f07d6118c58c42c98652199213ec2c905ee2e22080c10104f90c1618d817a85ef0c6c09784c7098605ea164c31b025e0abc0bd42c388be06b41a88374854b16dc09385ca850b131c5a641ab8a8a14ca0c1c3db046505ee34381270d4102460fc819b0432086c0c184c30122299c53882c915fe12da06dc219043e08741a5831f054a036c183412f855e06ac09785f902f60a141a5868a82f706ac09785f90a7e13f4022861307ea18740bd85ca851300f40034285833619a416c8219043a0a9415383f5006613b430941ab8336086410e83f106a2076401381ab0b1e14ec14282a4825f024c144812f0b960abe2618bf716cd0a761e8826e8513066c142c2d90b5904be10c821d025d06d62a8852683370bcc0cd41ab83b20d440d5419b83360cb40da828506b21262142ca050bf106d6196819b036a0a242e5419b865a066a0d5c219043a0b841f882c3004d066e0d581b5033509de0a28b108337066c50285eb0bce0c8409341b58126066a0d5c5b7033609dc093419b8356003c0cd85cb036a16dc1048277864216ea139c1010a9a0c42116c66f0912181a0dac1ab033601ec2cc41ab8b56066e179822d065a0a2432b81ab0bb60df40cd84c70c8a06d432941ab85e606aa116c4cb08e1089e2a2830884130d5410c821f076a117458c41b584320874170812e83570cb4502419b86ae0bda0c4c3f116fd04be1f888f6824f086410f845d069a2c645c3411f88ba0d3418340d594ae24ec06a89fa823b07fc05c81410255040610e821f09ad03d613b822681930d6415884b3095a07cc1d88b1f0975031e0ea87be814b07ac5fd400383da0d7400140a385de)))) (q (q (q (ReplayFast.packedGroup 6 0x40358099012a0f9c3bd401f80720fd4083400b88b601c45d984948003002c000806b02822082005c00100d602440058001026a044c000806b02ae0504402400b80d60004048800b000201ac16a814102b6207a005c06b0016007c03cc09901261e7200fc8a3012a1dea005c00100d6002c0a280991039002e035800102d2089c3e54001801608bc00080c3114e01e43f2806b003e1e840058821006a2d8c428846708ea2c0c20a81c91101030e000801f0f42024c035401f8002002c03c87e515ae214406181eb119e007c20780a9035e11844db89bf041a275a061c00100f21f9400588d9114e2b5c4288881033e05b40fd80c70a3e13fc286819708ea12fc20a8b211041002e06189b30015030e035800100f2235c00588d905d21f9404a87a1119e03c405288c507ea00e406140f1904222043f280ef0239030e1a185010a0e14dc2a082a9066a2d1a041c4d3042901e6000806b00f2020c58184cb08ce01ec16a811316fa030c3d088d9104210e44408b2f07a602e422b82830232231401b895281070004453807900d6011404987a08017000446b800b00d501e6000806b00f2235c01e80950f4101e646b800b8132229a004c3850725000600080090432002a004c0790106002c000806b1606132c2338b631726113c00482cd06fa01dc03a821303d2012c10f897b00ae23aa03cc00100160864000800b00d601ec3c6821b04121e7a029c8ed008d002e005822f0001002e029807903b201ac049875303fa1db40d3800b0409029e0d38b8c80f3000403588a500a61dec03c88970c1e0c6c196889f111a0ed422e82e707a216342c784d909b612445da842c80f307945fe4053800201ac02e816500a62b5c03c803f014e03c40cd808b06a2230a078c2c30fb1029e3f788410aee1eda029cad7100a229441980a70f96117c0778be100a60bbc2078a26814f2b5c1ad88a51066225c0ef8b5507a2081c446400988be11744244001801208040004009814e089403580930f3a207400488cd024e213c600887c80131f842bb8008814f089404c806a80f307f40e3405d800e07d42c2400180d60894000881d00ba1e7403c87e101de00d4053887d09922e445ad84bb082a213c23a81c8814f00d446a808f8aaa2c8c2ba407980ba1e740f2806b05aa23545fe88c110fa023c42781a302da01e4466408f843a001a02ec8cd103a01ac01e87e101de11745d58009807e2302000c06b068e0254047875300021d0c077800909921db45c88b5b03fe10542c480a680131d0c3cf82e9094a0fcc2b8400185aa01ac3cf82e90ea61db40d58007001207fc1a3849b0f2a0c9c22e821d0ec2029c0ef811b034605b42c3858d0b1e164c19983370a5e265c27f850d0a8e136c183851d08ee01740798193073e03c4000421d808207a40d98067015a038c5ca8bad1686101c23441ab8ea602fc3cf878d07e206dc20a84bf158a2df42058b7d0f2a142c22e822113f9023e01e89b3014a01ac0f581ab000e0d1c0318b3d0066087440b880f0f5a0c9c22e856b066a023a10ec22d11861f6445c821d01de0ce2116c5770fc61f7422e83f107a625a2112c06b1146201404a877b045a1f2c2bb8224845b01ac45180950ef6089e45183d9024e217441981a30a5e11d40a94225807e225a076c0ed121108863a980b90ed9087e10f8039006e1d0a10fc7d9006a1e3201ec03d000d08761f883f30fb100f6031803d1679002e2908b990f29000600580008437134c10a87430aee1d4a10cc4cb0505082658184150ea606de1f882e1029215fc21581bb036e15ba0e3c1fb0ff1070e5ca847a83570ba416f8bfb118505a60a88916814f14ac3b04091828205343d6406b81220f9c35982af0e5a01ac04b870a80d701ac04880a702be28e4262872f0e4a01dc25d83d3064e2efc558406b8122029c058870b012e1acc0358164816307b405784c51726061459c84ba812302c4385809101621c2c0b48730816302c405386db02be1cbc07c8731035608341e986fd017e06a405c801193d210841ef83a5074e0ea41d589eb13da279c4cf83f108be117400841ab8162029c36d81e9026a084c0ce84bd0976105423a84e30df902c639880b10e1606ac048c0910e5906ae0b4870a8337117c2ad40b19366058c053c0b10e160244053417b8aaa2b6406340b1814e0ee45818467001e044c0f383c30e621b243768b7d0796117c05480b1136e04dc36d40a78e5a029c38580970d6605a41f3873082d31bf436d80970d6607640cd86c901de04e40b4817b0dd9066e37e86db0e4a049c37683eb1802161c0a3850d0e5e155c23a8bb8814f1cb405b8731068e029c35981eb13961cbc56487250dfa1bb429883270a560bac19d40a795921bb437e81a303ba05b405386c915da117c2c68509015205fa053c72d15921bb40ee86fd02da0b5447981e90e5e083c0ce807315da117c1e9858d0b1e142426c84db02fe0cec24980a706d211d425f8415078e2bbc02c89af044105ee600872482d32d5c583803302d21c72093cbc9000d04960fb809e82030d740928297067e114417f406b89822432002c403024a0d7415b829705e208ec58483b1008201ac002823904821562048c6db0dfa07ec1578731034e0244080822f0e5d04060ec8b8d0a422b2c013860f0e39024618d872508ba0d341ba829b028e) (ReplayFast.packedGroup 6 0x4f40ff8b2085771e9c17486b8830b0d940c5836b0aba157c2a58acb15b60c140c2811b08f21dca001c18b00060a2c0388365031a11e456d855315f2145c2b0855706d61ab4174877e85171aa404c875c84fb1e0404c86b88477068c5e74227834609f20c0c16d03460602110c16d0301072604a80990ef1063600a809701321aaa0c5c1730011061e3a080950d8d05c63a380950d9d05be2be8404825b025438140f787fa0a2c15d8525129102761298a8a802302e40d483d3002100f6113822080170c8c00040098016027407b86d1025a002c04e80f70fda00f404e800b01ee1b44004812d812a1d22004c09d001603dc3f681eb0f521fbc07580b113661fac0e887f50fe611e4198817107e6002400640f782de03dc096410b882e001a07bcb5b1592030c0d9831f024e057c11d80f706ca28e404a86df0dc21b5c191810b031103de51c80f6825b1b540968367031a049c17b416f82de2d6c061800309922c1c0c380f786ca1a9c3ab87590e960ba41918479068e0f4c0d480f6830f025437086d308f20c3436c416f8daa2c1c096c0950e9903de1b58ac1092d004e04a87588017002c04e801301ee1b9403582d50dc61bc4080c323061d03de009800b00ba03dc08080950259040600982d50016004c02e809d020103de04a87608027002c04e80130dca1af4077816f0de203dc05886e30de607fc252858709fe2d3a0b7c013001602744d986e48027002c04e816f002604040588001012a06161b287390eca1d9c19182e9065d04b63b2875b01e30c8c185401382de002c04e83e7017e04b40f580eb03a205c41c2838d000e018c59e8013003603c40b183df11dd05be005816f013a26cc080416f801602741f389b3025b20e43d98577007e20c2095c45902e1040604a875c81ef03c409e86bc81e3052409d87ba81d703dc0c28ac5097d002e1b3831103de002c0d98ac91472049c0038067015a2eb4071818708a62df41d684bf04360b440b7400b862202740c680710646049c0e480f10d5a1c3c193800b00e20d941b582dd02021c1a005c07101e21bd423c80bf024e1ab4193832303de158426c80670256067400580ea825704b40b3830881e301c404a812706ca1dfc3bc82e9168e157409383350ed103ae0d480b903fe15742b084ff0a1a13640788497038a05ac095818b01d601dc0398900866b11e409443278dea1c44384847906190c46188831f95922d6c18cc4c902c50c2e1e9830a862302740c6831107b201c404a86f5061e1c3a188c36705ee01c4356877f0ef21da41b282e9168e15742a5847906250bde5b481f105ed0c3e1e980da861b23241da40db88f206a406d8583092d0c2e23c81a902522b3a0b7c36302dd0c265e186f4825b05040a1870e8253143427f8141035204b4094811c860b1adc35c84a50d490c0e0d38302829f0c8c1938794813b02740a780990da1053e04e8099029e2da4182414f813a02640a78127060b025c353414f8132027410086bb0dc20d9c0c684d50dbe05940a884bd07e628ec218814e813b026404e830507ce025c3544305813a026437986e3034e0004375830388f2073a04ec099013a07f41008b6904ea0c0c038836500a2025c35b86ab0646069c23c81010d5e0b741b5855d0ad2143429481970372029a181cb6904ea07f4100818d02a2025c35286b70d5607540d380a700e2147c291852706ca0c8c23c84ff09b2150424b8b21084e0daa04ec09d024e08040f88367031a0bde0a984d5158a09ca04ec09905ee076404b86ab027e069c1008367031a135404e42f7812e1ae2156cb07055a2d5a0bac4bd05ee12ea084c3550936076c01d8109167e161c2c8851909ba05d2084c3f70076042459f42b7843a0ada17bc18509710b3e21a844309790876167821d05190b3e12d826704d2248a164c931009e095449342b7882224ba010c021046d052e0ea814a83030c0426f818085570c3c02f8bf084e712ec25e80f704e506060ee818085530c0c4e98300834b016c0d2813f0a3e2c42153c50d0aad0a960ea83f516de13d429081ad17190a7618089d3061d052e0a581b104090276588851f09fe143404e429b83e6027a0c9c19300dd0a365358a9704c624c2145c3fd05760c2a144c6f905d221ca13ec4790a5d088611086d6826f04dc5ea427b828e051439b415182a22de2085c2dd09c1038e08580e280a3130405a81bd097612f41e1805084e70f0c0e1417d838a05f2137c2dd0ad507860f0803b07ea090616e824109f62d12120c3450a8214f45a5422785ba0b7c36f401f82aa007a02dc1a500b505460a8822684770d241a2874e845b0fd4116412f83b204ba116c13d0855089e113880902aa1eaa113c14902761f3a0a8c15d149e05443d840ed88fa2ab2060c0c1095d0366149828d075213c206ac0d501da246c06c89f0844b0e04582422185d20b7c409421f83d2042c0e8421d84da098448f421b83de2b8a104c1fb03fa1b4a103c3c9077a0a4a0fac2e905be1e420e4c34906861de20e3c1d903ae1ae20d5caa914961204555419b93420ea406b419387ce1352011c023052103b607680d482d32dcc28d82cf14c10466521891b049a2922079c89d112a0fac41840f18352112a063c1af07a60afa061c001098a01c60388091855e000203cc3e7000101c6000806b00e2228c1f3807880e3)) (q (ReplayFast.packedGroup 6 0x20d2022c04500c7000c05d404980061f340a6870c808b000c38686cb02721b7201fc27b0dc1007e001811e80370cb417d4015835a02a4046400989aa0022006c00d00f6003400a835b15ae0f9c11780bf00ba05440b28065007e018c1c1829f159a2784594801b1226032c4da400d8006005400f810903e22da45ab8b07104a204440c87fb08f20c0c40381b3000e049c1568beb0f5e114c07483f716fa003200fc01f002a01244d980451592049c0b14045936601740224049817e007c24e808903e22c1c5ab81271652012407581530036070c1de80bd02c223ba044c003003e0054377805d0f7215dc01f8842803f000c00a83e710aa221409381f108f203ac0e8816b063e000c1f38855024e1fa40ff8735003e069c0ea8099032d01a6001872680b3000c45040558006212a022c003093a1ee4377850310a603bc2bb8be1047e210a00fc00311562da441a4015803e005403d849d02e602fc117805d02ca00fc0038063159a2ca400d840f08be016200ac003003e005440c834d08c61fec02e847903460c840b787ae802b005400f804500060514100817317da07f40ef849d04ee147c286803f02a611d42ab82c310e10116001820102e62fb437f8479039e1c9a019c055127d00560018015003e05cc4d9885f17da07fc0b68479032e14342bc80031656228200ac01f002a07f404440158006007c24e8173002a025c05281eb0066017407583ed070607441988479001900ce00188710aee01743e1401580061c3437f8479014a068c00a8b6b0e4d007e019807b003e01a41f387ff101601141178826808b11e40e9819f03f6057410282a70a3d00ce001801f07ce209200fc095045e01a404a801f028a00fc02283e7000e018c5668033007a221c3e382a510e9007e02283e700f6218c3e881ff02da068c23c81db027603bc0cb850f0a2613d42828b21082a12f426388ad003e00fc44e40998a22148c13b40978006064a04ac00307ce22140ff816d034611e40cb88d30a1a15e4058406980d20f9c3704069812a0a1404b83e70e0609ec01ec0690079025e04a807b07ce1c4204ac00307ce1cd2044c0030402127426a806f0dba1ccc0a381ad056a1c9a00ac0030a560fac1a888ba8017000c0444009800601bc3864005800a002a001c0030011004e38182e50df1000e001801300e20d9400a8099012e1aac05786b0802b004c001807106ca0054057809503921ac2057c479062611340584095812a0604384400387ce004c00180af00e2017400980c10132025c09686aa818304b400a40af800603040098097015d03060098711012a02be02e827c8027002400984c503da05cc05784bb078602dc0ba833107962fe408788e48027000c02e89b3001200041b280c7025e030417483410025030606086e0818f26cc004800106ca0404063809505d20d040788772818f031c060c3230181040608080950f4e04b426841018e6e04b438040c782021c0a060cb5f08be031a05ac0b50806113c060847a8267076c054816d03420aaa097c827025a1ff201ec1d30079046e18d821c821300243f840c98986032207ac0f50395040e1eb81af057d03ce079832b01fe239a079c9d102f228aa073c17d020502360bf81bf029500f60fd845480170bc4200400380060f9c01f803d076601e41b28009021202345af85910a82039c4d980f305be002c1b540f38d8e002c137872881cf2d7c2c885410766039c005836b05be1bec36380f30e1104261b283b30e56206c45f887b05be05b40ff827481cf039c36c40f3833e04ba046c12d10dd00f6001803f07ce062c00480eb081e01e41b2831d007a001c03180f303d626cc59e81d100660cc425f8415059a042408d8227011a0b741444109863a0d941a1810902660b7c1b5855d0ac613fc2a584db15b6053c23c87c6829f04ec590822d03fe0232099c875119611e4174813282131c8c36783ff0e6e076c12040f3863a0d941a1836702a611d456d854d0aa62be456585170ac20fac1b581090e220b7c07941098132155c381403d863a0d94004818b021207ac4d981d1066212fc166814f007a046a0a7c8150dc21ffc16f847902671184553410980120d9c0a9847515b6153456583eb0dc2026440540e78132200a058c4610475000e00180e7030e00240998081012a025c38d86fb0db21c2407781ff01620424395413381ce061c001878b0d621d440e4857701621e6a073c0030012039c04a809700be01ac18e82fd054204cc05886e10e4605c40f089b30e6d04ce18e800900be0bf415086c10e0e1c4436a813303c21c3a073c0090006039c0a7818d016200041b281f505160b7c4d981848517002435582270d7107d63578793023626cc0fa418d80e2063423c836515b6154c57c85170ac2155c1b587770d5909d619181a308f20dac1c58196825b0c8c1134069954a147a001c003068601a413a80b10391000e0c58003012a025c035812d0dd61c2437d80b10e56002c113412d8006025404b806b05fa0c740c5828b0162002402f82a1030204b2145c06b0dca060437a400380061ac43ca81c906ca02c43cd83230e820a2c4d9879885170ba41714003829e000c09989b303160a2c038818d044e09f2001c0030002061400482bb07d6161c27f854b15b611d425f841505ee0ba423c84d085ef1adc35286a70d56) (ReplayFast.packedGroup 6 0x1045a180d707de0284217826e80972b24085803b02be007c06181b308f2012a028cbc700ce2f8a025c0b907a606a42e68bbf13d1010e13e823f076a08b201dc05d0246004600582ad01c60a2c0a180110a3e01ac23c84b10555004614582ad03f6075c09f8204801726cc0a18011027228e426281b300150046156806b003e00ec0e481e703662b2408581ff017e010c07c80108087079424d8081031a03ac07781950aa900ee23c8aed08be163426c805e802b13341224005803e010c0288005002a00ec0fb84c1016a12ea00ac0790076012c0348015010e0612025c4cf03da05d201dc03b099e2d6a01dcb6900ae2da4025803b00c602ec05e8161017202fc4a64005803e014403c8004810f024c046406983a6024c0a84051803e010c4d980a5001a0782021c139003e010c267821500a206cc51c4051831a160414482ad039201e40a1813300d1010e00f84c100f2007c02181f70976014405a404380d2007c15681bd028601c402181810391010e0f98272807706ec01d8186806f01e4046401f803e04b40f5800d006e06b40d98098806f04b40f5800d013200dc14f812d098a01ba01bc1eb020211e4006811b03ba05b400f819d08be2bb42c3858d0a1a142426c817f092603340cc401f825a026c0808087053e007c0858043023e15dc0be81a9017201e405f81eb023611e401b85cd129e2df408b8bd7178e035a021c0430136021c00f810b02fa03bc14f81e300de04040ff820b093601e4075811b03a202040b585190b0e0ed40874043810e0a7c0808043023606a40f5847900ca043a043c06f098a021a04dc087025a01bc061809b023602cc14f8ac9035a2bb42c3850d020202740ff8126813b040423c816d0346065a043c12d00f20262032c45d06422d42027c04f036202740dc892880bf0f4c0d784928093117c08184a280730d5c59d401580f202bc00a80790092024c02f40158092076c01c84f709ea14242908014807301e402480930152076c01c8137025d017e230814a809303e403c80e300720194024816f06a6021c02f8058810f076c07380868077086c144803b0285086e01c803502a107be17a8a4d08e506ee01b8039011904fe15a828b027e0aaa0dcc1b104a224d20d8c04f013a099c127892a813b09ac134809c809f0b24027826d04ae2a1a0b4c1b102d2146c11141b182d206c412f8247125506c6491825314c905c61e981ee823f047c0d881710359047e096811f036206b456b87910126226a0d8c873118601e43c88181117905c65b1811e825b04b439b82a10986243435b829b035a01ac39481810e0104b6096870f0e021ca4181806a825b05c409681ac82e31c0403580790d6e0604394413186b21192096cb63054104660e281b906be04c2064c01d15e902360b8808d01922d8c39c40c98e8603240b8808d001e1d1c23384750e820d3459582eb0a5503260d1873a811b1cf40b8873b034e02343a384c3090a2d9c25e832d00ee01d406483c502321cfa046c08d0e8504a608d8105029d039e27584e909f21424073410b80f2042c5ad82ab021601bc0af82a7055604bc01a81290211042e10681b1054e057c0938079025e06ec096828502160f4c0d48479092615ec56589b9098a0a920f7cae116fd06ee0848079025e089c0968181050906c607c8318825304b4154822682470854037411d829204ec0be4033856e103c0198a3c81c706c40d4824080af0ad405e80bb01c6047402b847900e1015e05c80bf13ca001c05689a900ae01cc483405780ae03944fa856d13f1047623a80bb035202f405c80510002029409481990a3e15e42898b2b0a0a04740dd827700b1038e05d80bd056a019c0f780bf1786038c5c482cf0572001c056821b02462f5c06b421783b2296a0d6c1ad042e215c15d800f106d085e37880790eca085c0498836842f085c26581ac842f06b4378884d057620dc15f8077042e084c09a81e908ba1eec3f980ef05062eac42242bf835a2fdc1be42bb8de201e404987648007000c45a406f800601ba15bc0030a050ad60018bcc855b000c37f42ab80061b72153c0030f5d0a9600188248543000c399429f8006236a146c0030f490a2e001870c8513000c38f428580061fea13ec0030edd09ee001882a84eb000c438426f800621a2120c00310bd08fe00188848477000c457422d800621da113c0031031087600188d283fb000c45941f580061e720f8c003114507ae00188d483c3000c46b41d5800622aa0e9c0031131073e001888e8397000c3dc41c980061bba0e1c003106906b600188528327000c42a418d80061b2a0c5c0030f85061e00187da830b000c3e6417d80061f9a0bcc0030fbd05c6001874482df000c3be415380061e1a0a8c0030f1d053e00187628297000c3cb414380061ad209cc0030e6904be0018754825b000c40e41278006208a08fc003118d046e00187a2821f000c46841018006220a078c003116d03b6001871481d3000c41e40cf80062032063c0030fa503060a1813f0e1d02f6001880701261d5205dc0030ede024c42f40af80063022052c0031151026600184e6812f132c1be409596ee065a046c74106061cea03cc00d00f1022604480ed08fa294c2438abe8113116c23f847d155e123452a407b856e046c03d828d04be29ca03dc26b019d019600187cd0152))) (q (q (ReplayFast.packedGroup 6 0x1f449680dd01a2270c01689f280172b4c071870700161c22000c00f14ce2a3c00080cd152203045c7871b011a10fc54a82a3050e25c2046ca67151e03341f18a90801f003c54882ef1389003e08a89c3001e005c072892c801f08d417c80ea801b0484035800f0d82003435e8b630045003e00786cf0d7e0c0c363400f801e017435e400f80f2023435f81810d8d0036006808d001e1b3c576858d0a8e0c04363400f801e008a071c2031491031e0638057019a288a063ca130106285a032ca151452036c05d82cb144100160118079084a001401780e30126016412081f108f2019205fc4cb0425018e0318159025902c605f80c7023d023e0478a70800303dc058800114cd03de496809b124903be0778a69123e02c453040ef81de00040528a8481df249c04d892e806f00dc3e440e781ce0264056892481cf24b405e8a66816f013c0c1804080f701ec53d8a9d017a24e203dc07b14e202e4492407b80ae0004499403d80f602d424b402f804600bc0b78045016e053c0fa803d04f902de017827d02de004414681d9034a04ba017c0e7005e26cc07c8162805f00bc5648425016e0a3409480e780060232047c933014a2a2201ac035011d001e0d38479162206d4003408f81de04f404740db81ce036c04e80cd143103d63fb8088808f00741598046808b0114117805101ea056c0a0814d0f6103d602281350225011602280030569011609a8045159203d45c580f7027600ae015810881ef050415340f5803e04740aa82a6806f1b140498036819702b413883e113860f0406589f2813f027c38382110045027e0118091013e07e40f981f70d5a1b9414e86c0813f027c011405f88b6118422e86e500be1c42078c37317ed03b625e84bb16a625d2075c07b0259006e263801a81d329f402b8aac808703d407980a90085039e50b8a1b013628a206dca15015e2842031c05100c61b52000c2630001033e1328000819b098400040c785b60002060c329000102fe1738000817b097c00040bb84ba000205cc269000102d619280008167096400040b184ae0002057c255000102b612980008157094400040a9849e0002052c24d000102761258000813709240004099848e0002043c26b0001020e133800080f70f44000406985022712031c1410181017e098801080bb0a6c00840218752008202bc25b000101560f2849b01561552028c15702b60504404404f80f60a54000404b85b20002024c3e3007500ae01582a480870f74021894701fa25ba021c0fb01fe2702020c293009e000201dc28f02d20002019c0f700010046008803302162b22019c01100462da405e4011893a00145b48011004602ec0a4842500de030c23c80bf00662df40b38023084a02fc05d8149178e10da019c1670739004624e8005084a010c0b18ac8801708ac0004007862e0ccc18a400180f200ec000804b0016224c1aa81e5039e00442638033111a11e4024888906ae183c177831b00ee222c22e83b700ca0bf42c6882f0a8e0c1c11482bd165a001c0208ad117b50126000804b00f2073c00884c7112200ec382800b0092224a008c04b0002073c008828311110046000804b097a105400588931712200438281b71121002e0258001055e073a000c05100160044019846708ea003c0b981cd1606068c03c803b000205dc0c0831b16a222c2028c00b002201e401d800f16b60004019883b107e11e40d48064801701e4005801116b603a40fe80790076014401a82a90475004626284c90022132c0784011899601e401d81e50066007c02881fd07e6155400885870b1e00d40aa850d09f22d14083810b03820714564837f01d1014600180c68097012c019820100f201c401d809300a21c64181871280a300cc14d86e703021c4a025c0ed012600ec00681fc8077054c01d878906b2003c3ba8033034e012c1bc822f07f605943618077141d012e0a9803b09861e2201dc03b0eea054c0258b630ebd012e0ef878500661e0c1db82eb016100ee3c2803306061e0a019c26f0066216410c803b10d600cc42c826f0dee01e43b5800f10da2194024c2e107e2056c0b8403b8066216413780790ed6003c43684d301060e8c5ad87c110ca20a4277886680671bdc04980790ed500ae015802f9366007a015c003020a0a9a011c0790021000e015800300ba004401d84c9098a007c0ad8023000e09f411f802f03ba06bc1e9804b16aa09d2011c02b034200ec2628003018601740088043000e00bc025803308f2008a019c12b066212fc1688ba48047000c003802f00ba004401d84c9003e056c05f84c5008607a40e88023022204344778bbf0065008e0f48bb1000e00bc02580bf098a132402482cd059612fc5be8bc708160144107812100ee008a028c20d043e035a025c2ed00820126069820d0c9500ae01d80c3008601740a7827b098a064c0d4847900ca0152001c03b0186010c015827b021203a42648003064a036a015c03b0186017400881e9017e012408580cf050a083c192847900560f5c03b8073046224d44ce89368093012416a801e8093050421283e30006131402480b9009608344ef4049809209ba025c1a11569012611f827d03be0d541928048808701740088ac902be007c09a80bf036600ec2628051009609f411f804307a607942c78b5509b609d40038067015a) (ReplayFast.packedGroup 6 0x140018711025a005400580790d5a06242c684d900061bd40028003025a0cec02f870880070824003800300d6001400a812d002616342a3800b0e060fc400c8353002e000437d845d0045001e002802700d611e400181a70032075c096872b06421b840038095014d001e0028479034e00640eb8001025a1b8401f80a7003a001c2918415047a1364063807d0079009e002806b034e0054005801906a604b41f882170606051c36c4019800a01e400a800b025a1aac0fd80030d720fc400c4023800a2b9c190808512fe2ccc4be4019800a04b400a800b06a2069c0ac8216802f01e400a801700322f5c011401780f2067400b800504120054005812d0006071c102851f0a422b2c013801300b61b8200bc201002d00b600280d880570f3c0574029800a0f7a011c00100fd005e00280168043000402e401f800a059a00ec1bf0231006e0078070802f0144031400980120b5c000800500ba00cc05080108013000400b801b00e601f4004401b803601bc0078071000202d4510401b80c2000400b80db07d201cc24540178142003200ac001005d00265108a23091e280a000c001004600540044001800200d407640018046001400083e30013016401540018012005c03b80750036000403480d4800301d401180050001006e03a8023000a006c000c3e30001006e13f8232801301bc00b8075004600141f18008802f01dc03a8023000a2cdc12183e9006e02e43fb8225003a06aa007c00f0046001403a8081017e0f8c0708b7d019602e4026401580460032007c097059a0242006c3e3000b006c00f8005001e00e4032801500e600a4020843d088e030406989a100190056002858b00e6003c023804e800b26cc002400d80860032002c00f002e00e4010801500e202d400280dd0485001604789c7077e01ec1f08005088e0eac01640218076005e0248031001e005c57e8020802f010400b823707622df404440318096005c018404b801e0124020809b166101260078047805e060a01dc00f00ca015c3ea80c68073003c060803900f22f5a01cc03b008e010401c8064808f00a40648040807701e401782430b160e0414c8bd7009d003e011800f01160fa4236400f8126022c01d8023008e01a400f800e808f007c01d80230116002201cc7d5007100ee045803b04f211b201dc41f01850076023801d0075011e05e80bb127500ee492808714fd00e62c580a2805700ac03b803b007201d414b811504660e0406280d6807700ac03a803304660e0403b80c5033500e6015807700ea045406b80c5071a2f02015c07501c200ea004c039001200ac056893a80732a8454480b3126500ae05580088043008403f401d830600ac01c801d04720e1417f4037809606441628bc080132a44043892c80030004004809d01662492004c93b014a29fa002c009000a016403a83af0092090c05882248013110c21e800500b201d403b83af00760f34036400580120f8c00483af000a015c1218225006a0172004c3af088210f404684430106015c121818f0fee011c01b80450a62019c03980088107110421e8082800b026415883e300b20b2c002409987c6016404c807309522d4c0444099858e033a041c3af009d015e02b80d0805303bc01480ef0106248404c892881370eec051408381de02b405e8a62805b0484016405780ae020c0574057813602a402b8a64813729ac04d8a86815f034405780cd14c1011e02380e9010602ec53b40dd879203d2068c0d114d2298c0558a7281a30344542809d152d034604c80bb1515000e15780028003000400140cf91fa000a00dc01b0005032e0788002818f2c6c0014015802a000a01cc0390005030e0f78002812f025c00140a38146000a060cb1d000502fe233800281730a0c00140b196ce000a049c9cd000502465818002811f0af4001408d899a000a045c4c700050206265800280fb0bcc001406f85de000a032c37d000501761bb800280b30dcc001405586e2000a025c36d000500d61ac800280670d5c001402f8c1e000a015c2c10005008e1968002803f0bd400140118162012c0054005852200ca001c023000a26cc0014009975a2eba002c005000701e40178011000600240b9806f003e1314061802b00aa007c11f803503150156040816d030207fc10e805502f1004602e8241001201e40178059030207c2004c05d00221274004807d0022017400f81c30006072c03c802f006a0422008c05d00ca00440ea807d80060c7a032c05d00de070c262819280bb01e4049802e809b08cc01d403f807e05140ae88268097012c058812c808f2a7c53780cd153500de0638064805b03cc06f8036805302e405480571239003e073808e8017002c016870680171be4011800b0d8a049439180470121002e007812d00161ba402e8028808f0c0c38d402d80460abc01486c500f21abc37c809103d22d8c05f86e9033a088438d4029804601e435786f9012200a43838b630dd2060438d402980f21abc39186f903f6003c09681a702f5003e11780228017003c00586af00521c8c0bd819f0df100a61578022801f07ec37c400b87ce022c3914001925a000454480e7022a021c54883a90195000649680790016003c53380cf152200041f1400b808a013450f8971008e299c067802915210006000800f14ce0be42248a1f0016)) (q (ReplayFast.packedGroup 2 0x40028009003e00a402980028017003c0028009097e0b4c0164005801a002c00280330041002e0058001004200cc07080b700c200aa005c001152e02d400d4005800a0042001c0d3000500260018045003e0022003c00100ba0b1c16680248007003c0038003013e1c22003c003000e1c241908070800f) (ReplayFast.packedGroup 1 0x2000c5fb806480070004007800700aa00140058009040e2df40078079002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16756 : (runProg 6 (evenMask 217) (s16756,get4 s16756 0) p16756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h76 h79 h80 h84 h91 h103 h106 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z346 71) 79) 103)
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have good : Claims4 f s16756 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5532 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1606,(R Z7631 u64 64),Z1606,Z1606⟩,Z2774,Z4327⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5696 u91 91) u107 107),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1858,Z7761,Z1858,Z1858⟩,(R u60 Z3056 60),(R Z4655 u106 106)⟩,⟨⟨Z1114,Z6811,Z1114,Z1114⟩,Z2150,Z3538,(R (R Z4845 u72 72) u91 91)⟩,⟨⟨Z1330,Z7027,Z1330,Z1330⟩,(R u113 Z2506 113),Z3863,Z5146⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5575 u87 87) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 (R u103 Z2827 103) 127),Z4426⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,(R Z7807 u64 64),Z1940,Z1940⟩,(R Z3180 u64 64),Z4715⟩,⟨⟨Z1144,Z6841,Z1144,Z1144⟩,(R u60 Z2245 60),Z3615,(R Z4872 u72 72)⟩,⟨⟨(R u20 Z1415 20),Z7493,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2528 49),(R Z3998 u72 72),(R Z5181 u107 107)⟩⟩,⟨⟨⟨Z292,(R Z5619 u107 107),Z292,Z292⟩,⟨(R u103 Z1797 103),Z7688,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2880,Z4516⟩,⟨⟨(R (R (R Z985 u67 67) u84 84) u87 87),(R Z5802 u107 107),(R (R (R Z985 u67 67) u84 84) u87 87),(R (R (R Z985 u67 67) u84 84) u87 87)⟩,⟨Z1974,Z7844,Z1974,Z1974⟩,(R u127 Z3292 127),(R Z4802 u72 72)⟩,⟨⟨(R u20 Z1207 20),Z6905,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2329,Z3691,(R Z5095 u106 106)⟩,⟨⟨(R u29 Z1474 29),Z7534,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2605 113),(R Z4032 u72 72),(R Z5444 u91 91)⟩⟩,⟨⟨⟨(R Z485 u12 12),(R Z5659 u91 91),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1832,Z7733,Z1832,Z1832⟩,(R u60 Z2962 60),(R Z4567 u107 107)⟩,⟨⟨(R u20 Z1003 20),(R Z6651 u64 64),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2046,Z3351,(R (R Z4824 u72 72) u87 87)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z6977,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,(R u109 Z2365 109),Z3760,(R Z5121 u107 107)⟩,⟨⟨(R u29 Z1508 29),Z7573,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2678 u84 84) u124 124),Z4154,(R Z5494 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5538 u87 87),Z35,Z35⟩,⟨Z1645,Z7638,Z1645,Z1645⟩,Z2780,Z4351⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5708,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1864,(R Z7775 u64 64),Z1864,Z1864⟩,(R u60 Z3066 60),(R Z4666 u106 106)⟩,⟨⟨Z1120,(R Z6817 u64 64),Z1120,Z1120⟩,Z2158,Z3566,(R (R Z4852 u72 72) u106 106)⟩,⟨⟨Z1355,(R Z7035 u64 64),Z1355,Z1355⟩,(R u113 Z2510 113),Z3874,Z5155⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5588 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1712,Z7667,Z1712,Z1712⟩,Z2859,(R Z4444 u106 106)⟩,⟨⟨(R u20 Z894 20),Z5743,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1948,(R Z7816 u64 64),Z1948,Z1948⟩,Z3195,(R Z4755 u72 72)⟩,⟨⟨Z1161,Z6849,Z1161,Z1161⟩,(R u60 Z2256 60),Z3619,(R (R Z4885 u72 72) u106 106)⟩,⟨⟨(R u60 (R u20 Z1422 20) 60),Z7499,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u113 Z2551 113),(R Z4006 u72 72),(R Z5418 u87 87)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5632 u106 106) u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1820,(R Z7704 u64 64),Z1820,Z1820⟩,Z2885,(R Z4531 u107 107)⟩,⟨⟨(R u20 Z991 20),Z5809,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u103 Z2009 103),(R u127 Z3299 127),(R (R Z4807 u72 72) u107 107)⟩,⟨⟨Z1211,Z6952,Z1211,Z1211⟩,(R u45 Z2333 45),Z3715,(R Z5102 u87 87)⟩,⟨⟨(R u29 Z1483 29),Z7543,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2615 113),(R Z4042 u72 72),Z5455⟩⟩,⟨⟨⟨Z502,(R Z5667 u91 91),Z502,Z502⟩,⟨Z1836,Z7741,Z1836,Z1836⟩,(R (R Z2993 u106 106) u124 124),Z4583⟩,⟨⟨(R u20 Z1007 20),Z6726,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z2050,Z3454,(R Z4829 u72 72)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z6987,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u16 Z2453 16),Z3764,(R Z5127 u91 91)⟩,⟨⟨(R u93 Z1528 93),Z7582,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2714 113),(R Z4166 u107 107),Z5501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5554 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1654 u95 95),Z7643,(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2785,Z4362⟩,⟨⟨(R Z722 u77 77),Z5713,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1868,(R Z7786 u64 64),Z1868,Z1868⟩,(R (R u60 Z3073 60) u64 64),(R Z4679 u107 107)⟩,⟨⟨Z1127,Z6823,Z1127,Z1127⟩,(R Z2211 u11 11),Z3575,(R Z4857 u72 72)⟩,⟨⟨Z1359,(R Z7237 u64 64),Z1359,Z1359⟩,(R u113 Z2514 113),Z3878,Z5161⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5599,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1751,Z7673,Z1751,Z1751⟩,Z2867,Z4454⟩,⟨⟨(R Z931 u84 84),(R Z5772 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1962,(R Z7822 u64 64),Z1962,Z1962⟩,(R Z3207 u125 125),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R Z1172 u7 7),Z6857,(R Z1172 u7 7),(R Z1172 u7 7)⟩,(R u45 Z2300 45),Z3642,(R (R Z4892 u72 72) u107 107)⟩,⟨⟨(R u60 (R u20 Z1431 20) 60),Z7505,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u113 Z2556 113),(R Z4014 u72 72),(R Z5427 u87 87)⟩⟩,⟨⟨⟨(R u16 Z367 16),(R Z5641 u107 107),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1824,Z7716,Z1824,Z1824⟩,(R u113 Z2927 113),Z4538⟩,⟨⟨(R u20 Z995 20),(R Z5843 u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u103 (R u71 Z2019 71) 103),Z3306,(R (R Z4813 u72 72) u87 87)⟩,⟨⟨Z1215,Z6963,Z1215,Z1215⟩,(R u45 Z2337 45),Z3722,(R (R Z5108 u87 87) u106 106)⟩,⟨⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z7547,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u60 Z2645 60),Z4138,Z5462⟩⟩,⟨⟨⟨(R u76 (R u75 Z595 75) 76),(R Z5675 u91 91),(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨Z1847,(R Z7747 u64 64),Z1847,Z1847⟩,(R Z2997 u106 106),Z4602⟩,⟨⟨(R u29 Z1056 29),Z6795,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u103 Z2059 103),Z3495,(R Z4834 u72 72)⟩,⟨⟨(R (R Z1304 u73 73) u91 91),(R Z7008 u64 64),(R (R Z1304 u73 73) u91 91),(R (R Z1304 u73 73) u91 91)⟩,Z2475,Z3827,(R Z5134 u91 91)⟩,⟨⟨(R u93 Z1532 93),(R Z7587 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2748,Z4172,(R Z5516 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5567 u87 87) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7653,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2815 127),(R Z4402 u87 87)⟩,⟨⟨(R u16 Z797 16),Z5720,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7798,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R u60 Z3078 60) u64 64),Z4702⟩,⟨⟨Z1135,Z6833,Z1135,Z1135⟩,(R Z2215 u11 11),Z3589,(R Z4866 u72 72)⟩,⟨⟨(R Z1384 u11 11),Z7290,(R Z1384 u11 11),(R Z1384 u11 11)⟩,(R u113 Z2518 113),(R Z3979 u72 72),(R Z5174 u106 106)⟩⟩,⟨⟨⟨Z263,Z5606,Z263,Z263⟩,⟨(R Z1762 u106 106),Z7680,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2873,(R Z4496 u91 91)⟩,⟨⟨(R u20 Z941 20),(R (R Z5796 u106 106) u107 107),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1968,Z7830,Z1968,Z1968⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R Z4766 u72 72)⟩,⟨⟨Z1203,(R Z6868 u64 64),Z1203,Z1203⟩,(R u45 Z2310 45),Z3674,Z5089⟩,⟨⟨(R u29 Z1469 29),Z7514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2588 49),(R (R Z4026 u72 72) u107 107),Z5438⟩⟩,⟨⟨⟨(R u16 Z373 16),(R Z5653 u91 91),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1828,Z7724,Z1828,Z1828⟩,(R u113 Z2939 113),Z4555⟩,⟨⟨(R u20 Z999 20),(R Z5858 u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,Z2042,Z3333,(R (R (R Z4819 u72 72) u87 87) u106 106)⟩,⟨⟨(R u20 Z1219 20),Z6972,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u109 Z2358 109),Z3737,(R Z5113 u87 87)⟩,⟨⟨(R u29 Z1504 29),Z7567,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2660,Z4146,(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R u76 Z605 76),(R (R Z5689 u91 91) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1853,Z7752,Z1853,Z1853⟩,(R u60 Z3009 60),Z4608⟩,⟨⟨Z1095,Z6803,Z1095,Z1095⟩,Z2070,Z3531,(R (R Z4840 u72 72) u91 91)⟩,⟨⟨Z1322,Z7012,Z1322,Z1322⟩,(R (R Z2484 u80 80) u111 111),Z3858,(R Z5141 u106 106)⟩,⟨⟨(R u93 Z1536 93),Z7621,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2764,Z4183,(R (R (R Z5526 u87 87) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5535 u87 87) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z1623 16),Z7635,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2775,Z4331⟩,⟨⟨Z671,(R Z5698 u91 91),Z671,Z671⟩,⟨Z1859,(R Z7762 u64 64),Z1859,Z1859⟩,(R u60 Z3060 60),(R Z4656 u106 106)⟩,⟨⟨Z1116,Z6812,Z1116,Z1116⟩,Z2151,Z3539,(R (R Z4847 u72 72) u91 91)⟩,⟨⟨Z1333,Z7028,Z1333,Z1333⟩,(R u113 Z2507 113),Z3864,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5577 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 (R u103 Z2830 103) 127),Z4431⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5738 u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z7809,Z1943,Z1943⟩,(R Z3181 u64 64),Z4716⟩,⟨⟨Z1146,Z6842,Z1146,Z1146⟩,(R u60 Z2248 60),Z3616,(R Z4874 u72 72)⟩,⟨⟨(R u60 Z1417 60),Z7494,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2532 49),(R Z3999 u72 72),Z5183⟩⟩,⟨⟨⟨Z293,Z5620,Z293,Z293⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7696 u64 64),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2881,Z4518⟩,⟨⟨(R (R (R Z986 u67 67) u84 84) u91 91),(R Z5803 u107 107),(R (R (R Z986 u67 67) u84 84) u91 91),(R (R (R Z986 u67 67) u84 84) u91 91)⟩,⟨Z1976,(R Z7847 u64 64),Z1976,Z1976⟩,(R u127 Z3293 127),(R Z4803 u72 72)⟩,⟨⟨(R u20 Z1208 20),Z6946,(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u45 Z2330 45),Z3707,(R Z5096 u107 107)⟩,⟨⟨(R u29 Z1475 29),(R Z7538 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2612 113),(R Z4034 u72 72),(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u76 Z496 76),(R Z5661 u91 91),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1833,Z7734,Z1833,Z1833⟩,Z2965,(R Z4568 u107 107)⟩,⟨⟨(R u20 Z1004 20),Z6719,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2047,Z3353,(R (R Z4826 u72 72) u91 91)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z6979,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,(R Z2381 u106 106),Z3761,Z5122⟩,⟨⟨(R u29 Z1509 29),Z7575,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2679 u84 84) u124 124),Z4155,(R Z5495 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5540 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1647,Z7640,Z1647,Z1647⟩,Z2781,Z4352⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5710 u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1865,Z7776,Z1865,Z1865⟩,(R u60 Z3067 60),(R Z4667 u106 106)⟩,⟨⟨Z1122,Z6818,Z1122,Z1122⟩,Z2159,Z3570,(R (R Z4853 u72 72) u107 107)⟩,⟨⟨Z1356,Z7212,Z1356,Z1356⟩,(R u113 Z2511 113),Z3875,(R Z5158 u106 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5593 u91 91),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1723,Z7668,Z1723,Z1723⟩,(R Z2864 u64 64),(R Z4447 u107 107)⟩,⟨⟨Z908,Z5745,Z908,Z908⟩,⟨Z1949,(R Z7817 u64 64),Z1949,Z1949⟩,Z3199,(R (R Z4756 u72 72) u91 91)⟩,⟨⟨(R Z1169 u7 7),Z6850,(R Z1169 u7 7),(R Z1169 u7 7)⟩,(R u60 Z2259 60),Z3620,(R (R Z4887 u72 72) u106 106)⟩,⟨⟨(R u20 Z1424 20),Z7501,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2552 113),(R Z4007 u72 72),(R Z5420 u87 87)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5633 u106 106),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1821,(R Z7711 u64 64),Z1821,Z1821⟩,Z2886,Z4534⟩,⟨⟨(R u20 Z992 20),Z5812,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u103 (R u71 Z2010 71) 103),(R u127 Z3300 127),(R Z4808 u72 72)⟩,⟨⟨(R u20 Z1212 20),Z6956,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u45 Z2334 45),Z3716,(R (R Z5103 u87 87) u91 91)⟩,⟨⟨(R u93 Z1485 93),Z7544,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2616 113),(R Z4043 u72 72),(R Z5458 u107 107)⟩⟩,⟨⟨⟨(R (R Z510 u73 73) u106 106),(R Z5668 u91 91),(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,⟨Z1837,Z7742,Z1837,Z1837⟩,(R Z2994 u124 124),Z4584⟩,⟨⟨(R u20 Z1008 20),Z6728,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R Z2053 u39 39),Z3455,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨Z1254,Z6994,Z1254,Z1254⟩,(R Z2456 u64 64),Z3773,(R Z5128 u91 91)⟩,⟨⟨(R u93 Z1529 93),Z7583,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2720 113),(R Z4167 u107 107),(R (R Z5509 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5555 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1655 u80 80) u95 95),Z7644,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,Z2786,Z4363⟩,⟨⟨(R u16 Z791 16),Z5715,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1869,Z7789,Z1869,Z1869⟩,(R (R u60 Z3074 60) u64 64),(R Z4687 u107 107)⟩,⟨⟨Z1131,Z6824,Z1131,Z1131⟩,(R Z2212 u11 11),Z3577,(R (R Z4861 u72 72) u106 106)⟩,⟨⟨(R Z1381 u11 11),Z7246,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u113 Z2515 113),Z3879,Z5163⟩⟩,⟨⟨⟨Z247,(R Z5602 u107 107),Z247,Z247⟩,⟨(R Z1759 u106 106),Z7676,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2868,Z4462⟩,⟨⟨(R Z932 u84 84),(R Z5774 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1963,Z7824,Z1963,Z1963⟩,(R Z3208 u125 125),(R (R Z4762 u72 72) u107 107)⟩,⟨⟨(R Z1173 u7 7),(R Z6862 u64 64),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u45 Z2302 45),Z3653,(R Z4894 u72 72)⟩,⟨⟨(R u76 Z1451 76),Z7506,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2557 113),(R Z4015 u72 72),Z5432⟩⟩,⟨⟨⟨(R u16 Z368 16),Z5643,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1825,Z7720,Z1825,Z1825⟩,(R u113 Z2928 113),Z4539⟩,⟨⟨(R u20 Z996 20),(R Z5845 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,(R u103 (R u71 Z2022 71) 103),Z3310,(R (R (R Z4814 u72 72) u87 87) u91 91)⟩,⟨⟨Z1216,Z6965,Z1216,Z1216⟩,(R u45 Z2338 45),Z3724,(R (R Z5109 u87 87) u107 107)⟩,⟨⟨(R u29 Z1501 29),Z7559,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u60 (R u20 Z2646 20) 60),Z4139,Z5468⟩⟩,⟨⟨⟨(R u76 (R u75 Z599 75) 76),(R Z5676 u91 91),(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,⟨Z1848,Z7748,Z1848,Z1848⟩,(R (R Z2998 u106 106) u124 124),Z4603⟩,⟨⟨(R u29 Z1057 29),Z6798,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u103 Z2061 103),Z3527,(R Z4836 u72 72)⟩,⟨⟨Z1307,Z7009,Z1307,Z1307⟩,Z2478,Z3829,(R Z5136 u91 91)⟩,⟨⟨(R u93 Z1533 93),(R Z7604 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2749,Z4174,(R Z5517 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5570 u87 87) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7654,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u103 Z2816 103),(R Z4404 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5721,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1930,Z7800,Z1930,Z1930⟩,(R u45 (R u29 Z3115 29) 45),Z4703⟩,⟨⟨Z1136,(R Z6838 u64 64),Z1136,Z1136⟩,Z2242,Z3594,(R (R Z4869 u72 72) u106 106)⟩,⟨⟨(R Z1385 u11 11),(R Z7291 u64 64),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u113 Z2519 113),(R Z3990 u72 72),(R Z5176 u106 106)⟩⟩,⟨⟨⟨Z267,(R Z5610 u106 106),Z267,Z267⟩,⟨(R Z1763 u106 106),(R Z7681 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2875,(R Z4498 u91 91)⟩,⟨⟨Z953,(R Z5797 u106 106),Z953,Z953⟩,⟨Z1971,Z7834,Z1971,Z1971⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R (R Z4799 u72 72) u87 87)⟩,⟨⟨Z1204,(R Z6873 u64 64),Z1204,Z1204⟩,(R u45 Z2312 45),Z3675,(R Z5090 u91 91)⟩,⟨⟨(R u29 Z1470 29),Z7516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2602 113),(R (R Z4027 u72 72) u107 107),Z5439⟩⟩,⟨⟨⟨Z459,(R Z5654 u91 91),Z459,Z459⟩,⟨Z1829,Z7725,Z1829,Z1829⟩,Z2946,Z4556⟩,⟨⟨(R u20 Z1000 20),Z5864,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z2043,Z3335,(R (R (R Z4820 u72 72) u87 87) u107 107)⟩,⟨⟨(R u20 Z1220 20),Z6973,(R u20 Z1220 20),(R u20 Z1220 20)⟩,(R u109 Z2359 109),Z3756,(R Z5115 u91 91)⟩,⟨⟨(R u29 Z1505 29),Z7570,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2666,Z4147,Z5476⟩⟩,⟨⟨⟨(R u76 Z607 76),(R (R Z5691 u91 91) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1854,(R Z7753 u64 64),Z1854,Z1854⟩,(R (R (R Z3049 u91 91) u107 107) u124 124),Z4615⟩,⟨⟨Z1107,(R Z6805 u64 64),Z1107,Z1107⟩,Z2073,Z3533,(R (R (R Z4842 u72 72) u91 91) u106 106)⟩,⟨⟨Z1327,Z7013,Z1327,Z1327⟩,(R (R Z2485 u80 80) u111 111),Z3859,(R Z5142 u107 107)⟩,⟨⟨(R u29 Z1554 29),(R Z7622 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2769,Z4184,(R (R Z5527 u87 87) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5536 u87 87) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1628 u64 64),Z7636,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2776,Z4336⟩,⟨⟨(R u16 Z682 16),(R Z5700 u91 91),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1860,Z7769,Z1860,Z1860⟩,(R u60 Z3061 60),(R Z4658 u106 106)⟩,⟨⟨Z1117,Z6815,Z1117,Z1117⟩,Z2156,Z3540,(R Z4849 u72 72)⟩,⟨⟨Z1335,Z7029,Z1335,Z1335⟩,(R u113 Z2508 113),Z3866,(R Z5151 u107 107)⟩⟩,⟨⟨⟨Z87,(R Z5579 u87 87),Z87,Z87⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2840,(R Z4442 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5739 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,Z7810,Z1945,Z1945⟩,(R Z3182 u64 64),(R Z4753 u72 72)⟩,⟨⟨Z1147,(R Z6847 u64 64),Z1147,Z1147⟩,(R u60 Z2250 60),Z3617,(R (R (R Z4883 u72 72) u106 106) u107 107)⟩,⟨⟨(R u20 Z1418 20),Z7495,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2549 113),(R (R Z4002 u72 72) u91 91),Z5185⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5621,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1818,Z7699,Z1818,Z1818⟩,Z2883,Z4519⟩,⟨⟨(R (R (R Z988 u67 67) u87 87) u91 91),(R Z5805 u107 107),(R (R (R Z988 u67 67) u87 87) u91 91),(R (R (R Z988 u67 67) u87 87) u91 91)⟩,(R u103 Z2004 103),(R u127 Z3294 127),(R Z4804 u72 72)⟩,⟨⟨Z1209,Z6947,Z1209,Z1209⟩,(R u45 Z2331 45),Z3708,Z5097⟩,⟨⟨(R u29 Z1477 29),Z7539,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2613 113),(R Z4035 u72 72),(R Z5450 u91 91)⟩⟩,⟨⟨⟨(R u76 Z497 76),(R Z5663 u91 91),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1834,Z7735,Z1834,Z1834⟩,Z2979,Z4575⟩,⟨⟨(R u20 Z1005 20),Z6720,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2048,Z3417,(R Z4827 u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R Z6981 u64 64),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u45 Z2383 45),Z3762,Z5123⟩,⟨⟨(R u29 Z1510 29),Z7576,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2680 u84 84) u124 124),(R Z4162 u106 106),(R Z5497 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5546 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1650,Z7641,Z1650,Z1650⟩,Z2782,Z4354⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5711 u107 107),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1866,Z7779,Z1866,Z1866⟩,(R u60 Z3068 60),(R Z4675 u107 107)⟩,⟨⟨Z1124,Z6821,Z1124,Z1124⟩,Z2161,Z3572,(R Z4854 u72 72)⟩,⟨⟨Z1357,Z7224,Z1357,Z1357⟩,(R u113 Z2512 113),Z3876,(R Z5159 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5594 u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1734,Z7669,Z1734,Z1734⟩,(R Z2865 u64 64),Z4451⟩,⟨⟨Z926,Z5748,Z926,Z926⟩,⟨Z1956,Z7820,Z1956,Z1956⟩,(R Z3205 u125 125),(R Z4757 u72 72)⟩,⟨⟨Z1170,(R Z6855 u64 64),Z1170,Z1170⟩,(R u76 Z2286 76),Z3637,(R (R Z4889 u72 72) u107 107)⟩,⟨⟨(R u60 Z1426 60),Z7503,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2553 113),(R Z4011 u72 72),(R (R Z5425 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u16 Z364 16),(R Z5634 u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1822,Z7712,Z1822,Z1822⟩,Z2889,Z4535⟩,⟨⟨(R u20 Z993 20),(R (R Z5838 u106 106) u107 107),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u103 (R u71 Z2013 71) 103),Z3304,(R Z4809 u72 72)⟩,⟨⟨(R u20 Z1213 20),Z6959,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u45 Z2335 45),Z3718,(R Z5104 u87 87)⟩,⟨⟨(R u93 Z1486 93),(R Z7545 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2617 113),(R Z4044 u72 72),Z5459⟩⟩,⟨⟨⟨(R u76 (R u75 Z593 75) 76),(R Z5670 u91 91),(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨Z1838,Z7743,Z1838,Z1838⟩,(R (R Z2995 u106 106) u124 124),(R Z4595 u106 106)⟩,⟨⟨(R u20 Z1009 20),Z6793,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u103 Z2057 103),Z3456,(R (R Z4832 u72 72) u107 107)⟩,⟨⟨(R u29 Z1255 29),Z7001,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2472,Z3823,(R (R Z5132 u91 91) u107 107)⟩,⟨⟨(R u93 Z1530 93),Z7585,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2731 u125 125),Z4170,(R Z5510 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5557 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1656 u80 80) u95 95),Z7645,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,Z2787,Z4364⟩,⟨⟨(R u16 Z792 16),(R Z5718 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1870,(R Z7790 u64 64),Z1870,Z1870⟩,(R (R u60 Z3075 60) u64 64),Z4694⟩,⟨⟨Z1132,Z6826,Z1132,Z1132⟩,(R Z2213 u11 11),Z3578,(R Z4863 u72 72)⟩,⟨⟨Z1382,Z7276,Z1382,Z1382⟩,(R u113 Z2516 113),Z3881,(R (R Z5172 u106 106) u107 107)⟩⟩,⟨⟨⟨Z261,Z5603,Z261,Z261⟩,⟨(R Z1760 u106 106),(R Z7677 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2870,(R (R Z4487 u91 91) u106 106)⟩,⟨⟨(R Z933 u84 84),Z5779,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1964,Z7825,Z1964,Z1964⟩,(R Z3209 u125 125),(R Z4763 u72 72)⟩,⟨⟨Z1201,Z6863,Z1201,Z1201⟩,(R u45 Z2303 45),Z3671,(R Z4896 u72 72)⟩,⟨⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z7507,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,(R u113 Z2558 113),(R (R Z4022 u72 72) u106 106),Z5434⟩⟩,⟨⟨⟨(R u16 Z370 16),Z5645,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1826,Z7721,Z1826,Z1826⟩,(R u113 Z2933 113),Z4546⟩,⟨⟨(R u20 Z997 20),(R Z5853 u107 107),(R u20 Z997 20),(R u20 Z997 20)⟩,(R (R u103 Z2024 103) u111 111),(R Z3316 u124 124),(R (R Z4815 u72 72) u87 87)⟩,⟨⟨Z1217,Z6966,Z1217,Z1217⟩,(R u45 Z2339 45),Z3733,(R Z5110 u87 87)⟩,⟨⟨(R u29 Z1502 29),(R Z7560 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u20 Z2647 20),(R Z4142 u91 91),Z5469⟩⟩,⟨⟨⟨(R u76 (R u75 Z600 75) 76),(R Z5678 u91 91),(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨Z1850,Z7749,Z1850,Z1850⟩,Z2999,Z4604⟩,⟨⟨(R u93 Z1077 93),Z6799,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2064 103),Z3528,(R (R Z4838 u72 72) u91 91)⟩,⟨⟨Z1315,Z7010,Z1315,Z1315⟩,(R Z2482 u111 111),Z3830,Z5138⟩,⟨⟨(R u93 Z1534 93),Z7610,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2750,Z4175,(R Z5519 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z5572 u87 87) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7655,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2819 103),(R Z4415 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5723,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,(R Z7802 u64 64),Z1936,Z1936⟩,Z3158,Z4704⟩,⟨⟨Z1142,Z6839,Z1142,Z1142⟩,Z2243,Z3596,(R (R Z4870 u72 72) u107 107)⟩,⟨⟨Z1413,Z7489,Z1413,Z1413⟩,(R u113 Z2521 113),(R Z3991 u72 72),(R Z5178 u107 107)⟩⟩,⟨⟨⟨Z290,Z5612,Z290,Z290⟩,⟨Z1765,Z7685,Z1765,Z1765⟩,Z2877,(R Z4507 u91 91)⟩,⟨⟨Z954,(R Z5798 u106 106),Z954,Z954⟩,⟨Z1972,Z7835,Z1972,Z1972⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z4800 u72 72)⟩,⟨⟨Z1205,Z6876,Z1205,Z1205⟩,(R u109 Z2315 109),Z3677,Z5091⟩,⟨⟨(R u29 Z1471 29),Z7517,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2603 113),(R Z4030 u72 72),Z5441⟩⟩,⟨⟨⟨Z469,(R (R Z5657 u91 91) u107 107),Z469,Z469⟩,⟨Z1830,(R Z7726 u64 64),Z1830,Z1830⟩,(R u60 Z2958 60),(R Z4563 u106 106)⟩,⟨⟨(R u20 Z1001 20),Z6533,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z2044,Z3337,(R (R Z4821 u72 72) u87 87)⟩,⟨⟨Z1221,Z6974,Z1221,Z1221⟩,(R u109 Z2363 109),Z3758,Z5116⟩,⟨⟨(R u29 Z1506 29),Z7571,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2675 u124 124),Z4151,(R (R Z5488 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u76 Z611 76),(R (R Z5693 u91 91) u107 107),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1856,Z7756,Z1856,Z1856⟩,(R u60 Z3054 60),Z4616⟩,⟨⟨Z1108,Z6806,Z1108,Z1108⟩,(R u45 Z2084 45),Z3534,(R (R (R Z4843 u72 72) u91 91) u107 107)⟩,⟨⟨Z1328,Z7017,Z1328,Z1328⟩,(R (R Z2486 u80 80) u111 111),Z3860,Z5143⟩,⟨⟨(R u29 Z1555 29),Z7624,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2772,Z4318,(R (R Z5528 u87 87) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z5537 u87 87),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨Z1643,Z7637,Z1643,Z1643⟩,Z2779,(R Z4347 u107 107)⟩,⟨⟨Z696,(R Z5703 u91 91),Z696,Z696⟩,⟨Z1863,Z7770,Z1863,Z1863⟩,(R u60 Z3062 60),(R Z4659 u106 106)⟩,⟨⟨Z1119,Z6816,Z1119,Z1119⟩,Z2157,Z3542,(R Z4850 u72 72)⟩,⟨⟨Z1354,Z7034,Z1354,Z1354⟩,(R u113 Z2509 113),Z3873,Z5152⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5582 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7664,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2846,(R Z4443 u106 106)⟩,⟨⟨Z883,(R Z5741 u107 107),Z883,Z883⟩,⟨Z1946,Z7815,Z1946,Z1946⟩,Z3183,(R (R Z4754 u72 72) u87 87)⟩,⟨⟨Z1155,Z6848,Z1155,Z1155⟩,(R u60 Z2254 60),Z3618,(R (R Z4884 u72 72) u106 106)⟩,⟨⟨(R u60 Z1420 60),Z7498,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2550 113),(R (R Z4003 u72 72) u91 91),Z5188⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5623,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1819,Z7702,Z1819,Z1819⟩,Z2884,(R Z4527 u106 106)⟩,⟨⟨(R u20 Z990 20),Z5807,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u103 (R u71 Z2007 71) 103),(R u127 Z3298 127),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨Z1210,Z6950,Z1210,Z1210⟩,(R u45 Z2332 45),Z3710,Z5100⟩,⟨⟨(R u29 Z1478 29),Z7540,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u113 Z2614 113),(R Z4036 u72 72),(R Z5452 u91 91)⟩⟩,⟨⟨⟨(R u76 Z499 76),(R (R Z5665 u91 91) u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1835,(R Z7740 u64 64),Z1835,Z1835⟩,Z2990,Z4576⟩,⟨⟨(R u20 Z1006 20),Z6723,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2049,Z3452,(R Z4828 u72 72)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z6984,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,Z2435,Z3763,Z5125⟩,⟨⟨(R u93 Z1527 93),Z7578,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2708 113),(R Z4163 u106 106),Z5499⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5553 u87 87) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z7642 u64 64),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,Z2784,Z4356⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5712,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1867,(R Z7781 u64 64),Z1867,Z1867⟩,(R u60 Z3072 60),(R Z4676 u107 107)⟩,⟨⟨Z1125,Z6822,Z1125,Z1125⟩,Z2210,Z3574,(R Z4855 u72 72)⟩,⟨⟨Z1358,Z7235,Z1358,Z1358⟩,(R u113 Z2513 113),Z3877,Z5160⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5598,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1737,Z7671,Z1737,Z1737⟩,(R Z2866 u64 64),Z4452⟩,⟨⟨(R Z930 u84 84),(R Z5769 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1957,Z7821,Z1957,Z1957⟩,(R Z3206 u125 125),(R Z4759 u72 72)⟩,⟨⟨(R Z1171 u7 7),Z6856,(R Z1171 u7 7),(R Z1171 u7 7)⟩,(R (R (R Z2289 u106 106) u107 107) u124 124),Z3639,(R (R Z4890 u72 72) u107 107)⟩,⟨⟨(R u60 (R u20 Z1428 20) 60),Z7504,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u113 Z2554 113),(R Z4012 u72 72),(R Z5426 u87 87)⟩⟩,⟨⟨⟨Z366,(R Z5638 u107 107),Z366,Z366⟩,⟨Z1823,Z7715,Z1823,Z1823⟩,(R u113 Z2921 113),Z4536⟩,⟨⟨(R u20 Z994 20),(R (R Z5841 u106 106) u107 107),(R u20 Z994 20),(R u20 Z994 20)⟩,(R u103 (R u71 Z2016 71) 103),Z3305,(R Z4811 u72 72)⟩,⟨⟨(R u20 Z1214 20),Z6960,(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u45 Z2336 45),Z3719,(R Z5106 u87 87)⟩,⟨⟨(R u93 Z1493 93),Z7546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2628,(R Z4134 u87 87),Z5460⟩⟩,⟨⟨⟨(R u76 (R u75 Z594 75) 76),(R (R Z5673 u91 91) u106 106),(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨Z1839,Z7745,Z1839,Z1839⟩,(R (R Z2996 u106 106) u124 124),(R Z4599 u107 107)⟩,⟨⟨(R u29 Z1044 29),Z6794,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u103 Z2058 103),Z3458,(R Z4833 u72 72)⟩,⟨⟨(R u93 Z1287 93),Z7004,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2473,Z3826,(R Z5133 u91 91)⟩,⟨⟨(R u93 Z1531 93),Z7586,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2734,Z4171,(R (R Z5515 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R Z5566 u87 87) u106 106) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1657 u80 80) u95 95),Z7646,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,Z2791,(R Z4378 u87 87)⟩,⟨⟨(R u16 Z793 16),(R Z5719 u107 107),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7797,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R u60 Z3077 60) u64 64),Z4696⟩,⟨⟨Z1133,Z6831,Z1133,Z1133⟩,(R Z2214 u11 11),Z3579,(R Z4864 u72 72)⟩,⟨⟨(R Z1383 u11 11),Z7285,(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u113 Z2517 113),(R Z3978 u72 72),(R Z5173 u106 106)⟩⟩,⟨⟨⟨Z262,Z5604,Z262,Z262⟩,⟨Z1761,Z7679,Z1761,Z1761⟩,Z2871,(R Z4495 u91 91)⟩,⟨⟨Z934,Z5781,Z934,Z934⟩,⟨Z1967,(R Z7826 u64 64),Z1967,Z1967⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z4764 u72 72)⟩,⟨⟨(R u20 Z1202 20),Z6867,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2305 45),Z3672,(R Z4899 u72 72)⟩,⟨⟨(R u29 Z1468 29),Z7509,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2587 49),(R (R Z4023 u72 72) u106 106),(R Z5437 u107 107)⟩⟩,⟨⟨⟨(R u16 Z371 16),Z5648,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1827,(R Z7722 u64 64),Z1827,Z1827⟩,(R u113 Z2934 113),Z4547⟩,⟨⟨(R u20 Z998 20),(R Z5855 u107 107),(R u20 Z998 20),(R u20 Z998 20)⟩,Z2030,Z3325,(R (R Z4817 u72 72) u87 87)⟩,⟨⟨(R u20 Z1218 20),Z6971,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2357 109),Z3735,(R Z5111 u87 87)⟩,⟨⟨(R u29 Z1503 29),(R Z7565 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u60 (R u20 Z2648 20) 60),(R Z4143 u91 91),Z5471⟩⟩,⟨⟨⟨(R u76 (R u75 Z601 75) 76),(R (R Z5688 u91 91) u106 106),(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨Z1852,Z7751,Z1852,Z1852⟩,(R u60 Z3003 60),Z4607⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z6800,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,Z2067,Z3530,(R (R Z4839 u72 72) u91 91)⟩,⟨⟨Z1321,Z7011,Z1321,Z1321⟩,(R (R Z2483 u80 80) u111 111),Z3854,Z5139⟩,⟨⟨(R u93 Z1535 93),Z7612,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2754,Z4182,(R (R Z5521 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z5573 u87 87) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7659 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 (R u103 Z2821 103) 127),(R Z4422 u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5732 u106 106) u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,Z7805,Z1937,Z1937⟩,(R Z3179 u64 64),Z4714⟩,⟨⟨Z1143,Z6840,Z1143,Z1143⟩,Z2244,Z3614,(R Z4871 u72 72)⟩,⟨⟨Z1414,Z7490,Z1414,Z1414⟩,(R u49 Z2525 49),(R (R Z3994 u72 72) u87 87),(R Z5179 u107 107)⟩⟩,⟨⟨⟨Z291,Z5615,Z291,Z291⟩,⟨(R Z1788 u39 39),(R Z7686 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2878,Z4515⟩,⟨⟨(R (R (R (R Z983 u67 67) u84 84) u87 87) u91 91),(R Z5800 u106 106),(R (R (R (R Z983 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z983 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1973,Z7840,Z1973,Z1973⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R (R Z4801 u72 72) u91 91)⟩,⟨⟨(R u20 Z1206 20),Z6881,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3679,Z5092⟩,⟨⟨(R u29 Z1473 29),Z7519,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2604 113),(R Z4031 u72 72),(R Z5443 u91 91)⟩⟩,⟨⟨⟨Z478,(R Z5658 u91 91),Z478,Z478⟩,⟨Z1831,Z7730,Z1831,Z1831⟩,(R u60 Z2959 60),(R Z4564 u106 106)⟩,⟨⟨(R u20 Z1002 20),Z6537,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z2045,Z3339,(R (R Z4822 u72 72) u87 87)⟩,⟨⟨Z1242,Z6975,Z1242,Z1242⟩,(R u109 Z2364 109),Z3759,Z5117⟩,⟨⟨(R u29 Z1507 29),Z7572,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2676 u84 84) u124 124),Z4152,(R Z5489 u106 106)⟩⟩,⟨⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5694 u91 91) u107 107),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1857,(R Z7758 u64 64),Z1857,Z1857⟩,(R u60 Z3055 60),(R (R Z4651 u106 106) u107 107)⟩,⟨⟨Z1111,Z6807,Z1111,Z1111⟩,(R (R (R Z2133 u73 73) u106 106) u107 107),Z3536,(R (R Z4844 u72 72) u91 91)⟩,⟨⟨Z1329,Z7019,Z1329,Z1329⟩,(R u49 Z2505 49),Z3861,Z5144⟩,⟨⟨(R u29 Z1564 29),Z7625,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2773,Z4326,(R (R Z5530 u87 87) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16756 ok16756)
