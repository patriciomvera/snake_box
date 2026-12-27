import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s30846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651596) (lf 123158389325902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 8855401031261475225664) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8559955861018387841038) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 1080969475564880044) (lf 109962840309806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123159329734856) (lf 1107970729880502284) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167116) (lf 8707655918795945803798) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691241495) (lf 3375485) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322647) (lf 138552693194836) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 1071953478740197424) (lf 6510288969) (lf 6510288969)) (node (lf 112434676557187077582389300) (lf 8560262142076933308496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10773348927598900822020) (lf 138551552344094) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 9297969755648862617644) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 7969822176946659196936) (lf 6375989279) (lf 6375989279)) (lf 136905775456473))) (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 1135039058432458864) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 9298122893429356281928) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 8781388847497343172622) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835717) (lf 3293521) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933397) (lf 1107970730014720014) (lf 5704933397) (lf 5704933397)) (node (lf 16040911023) (lf 9002983967960930648086) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155863) (lf 13087637548) (lf 5973155863) (lf 5973155863)) (node (lf 8120639541) (lf 819740899323330588) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867454570696) (lf 1071975468972752984) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104664330421)) (node (node (lf 12282290311) (lf 1135014320024813612) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 9298023799943902789678) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 6493893502061884063756) (lf 876645) (lf 876645)) (lf 2072701))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221927) (lf 136349911810076) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 129752774959212) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943819) (lf 7969669061156398088212) (lf 16040943819) (lf 16040943819))) (node (node (lf 11678113930) (lf 3318163) (lf 11678113930) (lf 11678113930)) (node (lf 134702859460773) (lf 12885540928) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 972862741730230294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584161841) (lf 7969930278730879074340) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164980977407000588) (lf 1597518) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 100060793061406) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 9076428662987640897544) (lf 1826971) (lf 1826971)) (lf 16712130791)) (node (node (lf 11879620745) (lf 1135006073083625524) (lf 11879620745) (lf 11879620745)) (node (lf 5704884297) (lf 7822338320538517733428) (lf 5704884297) (lf 5704884297)) (node (lf 1990851) (lf 6125057699778824273932) (lf 1990851) (lf 1990851)) (lf 135255903944894))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446957) (lf 95669054717996) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 1098963530357309448) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 8560262109091584475156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946329093) (lf 3178861) (lf 1946329093) (lf 1946329093)) (node (lf 65424633159703) (lf 116561923440716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101266) (lf 1044925281758674980) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1085497268139327664) (lf 7674674293757002055728) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1835164) (lf 810737553593761820) (lf 1835164) (lf 1835164)) (node (lf 1400987) (lf 1080976068271767582) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 7969669054559328321544) (lf 15101305045) (lf 15101305045)) (lf 8121147449)) (node (node (lf 3154485291) (lf 1080971125838446656) (lf 3154485291) (lf 3154485291)) (node (lf 663625) (lf 9298077847537477845046) (lf 663625) (lf 663625)) (node (lf 16443613413) (lf 9002803818478277361676) (lf 16443613413) (lf 16443613413)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 1135023665269669972) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 9150666030031676768320) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 6493929531958414721038) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 3293511) (lf 24740957888523) (lf 24740957888523)) (node (lf 7717953587) (lf 117659421818926) (lf 7717953587) (lf 7717953587)) (node (lf 1080987069898653896) (lf 738668406630473742) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 8560117995003019984918) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 972878682836893752) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905641320629) (lf 9003056057440805912656) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15369347237) (lf 810742501865848876) (lf 15369347237) (lf 15369347237)) (node (lf 12684992669) (lf 7822320301741961707564) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297)) (lf 136905641238713))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 10469228572) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996941) (lf 9150666036628746534988) (lf 5167996941) (lf 5167996941)) (node (lf 15638241481) (lf 6789194530728616263694) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 3490133) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 105565330604086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241820693) (lf 792718756500865044) (lf 6241820693) (lf 6241820693)) (node (lf 7584211049) (lf 6789149506826970382372) (lf 7584211049) (lf 7584211049))) (node (node (lf 5973155849) (lf 13087703092) (lf 5973155849) (lf 5973155849)) (node (lf 12416639157) (lf 7527172387765978988572) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1108013062084804712) (lf 761931) (lf 761931)) (lf 9298276040563618382004)) (node (node (lf 8486322024707295297670) (lf 107214061289518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 9298059828740921819182) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 6051198665889813790732) (lf 1892581) (lf 1892581)) (lf 139104664527037))) (node (node (node (lf 1105927) (lf 3506479) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 12080021534) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465227) (lf 698136016694919176) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 8560027921910960783380) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 131954281152576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986683991) (lf 1071941933532561430) (lf 7986683991) (lf 7986683991)) (node (lf 132507192107217) (lf 9002947946860493013028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537312397) (lf 14362894422) (lf 10537312397) (lf 10537312397)) (node (lf 417835) (lf 1135007169977434142) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 9076437670186895654920) (lf 999920077649821850) (lf 999920077649821850)) (lf 136905775440055)) (node (node (lf 15637717129) (lf 963870386754863158) (lf 15637717129) (lf 15637717129)) (node (lf 1459221260487163908) (lf 9150666023434607001652) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7315726437) (lf 8560027917512914272268) (lf 7315726437) (lf 7315726437)) (lf 8389533793))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 1369155863667154990) (lf 109962706092076) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750395977) (lf 698140415009931276) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 9003074038853966594068) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 136353133035596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 828753601303609382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662547) (lf 8707800048277673082928) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033958556) (lf 94568939094046) (lf 15033958556) (lf 15033958556)) (node (lf 4362575917) (lf 1008923970718318622) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 8781388844198808289288) (lf 14832804045) (lf 14832804045)) (lf 8121131097)) (node (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 9150548930943806783542) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 8707691942095406694412) (lf 1892455) (lf 1892455)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 1080987066810892384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127557309112456) (lf 7822338331533634011208) (lf 127557309112456) (lf 127557309112456)) (node (lf 13282196226605860044900) (lf 8707538820807587446798) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887652997285959254020) (lf 3440973) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 792718756098211854) (lf 14430150867) (lf 14430150867)) (node (lf 61030076637231) (lf 7969930271034297679894) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963870385950048390) (lf 3244417) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 136355548954736) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 1098979474550980664) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028069) (lf 9003056061838852423768) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412526040113556504708) (lf 94568939372588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 8707836055084459556872) (lf 123710025179345) (lf 123710025179345)) (lf 1121531563521933496))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 100066027552796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315496973) (lf 9150666041026793046100) (lf 7315496973) (lf 7315496973)) (node (lf 16712016073) (lf 8560117990604973473806) (lf 16712016073) (lf 16712016073))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319253) (lf 1062934734143586324) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584210993) (lf 6789194542823244169252) (lf 7584210993) (lf 7584210993))) (node (node (lf 1261056277933621256) (lf 13087801408) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16711622839) (lf 783720896249823262) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 1099009161364930670) (lf 680011) (lf 680011)) (lf 2023543)) (node (node (lf 15637733541) (lf 819754099167117364) (lf 15637733541) (lf 15637733541)) (node (lf 12953575609) (lf 9150666020136072118318) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (lf 139104060407996))) (node (node (node (lf 73735) (lf 3309873) (lf 73735) (lf 73735)) (node (lf 8781442908838841073806) (lf 13690830878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 747682759421771784) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 7969786154746709934100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 13422411848) (lf 1499191) (lf 1499191)) (node (lf 6376054807) (lf 792723704772952100) (lf 6376054807) (lf 6376054807)) (node (lf 132507191877809) (lf 8781695104366632828964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414155484147122316) (lf 16107462768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 918844280247222302) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 6493920521460625080328) (lf 8389402717) (lf 8389402717)) (lf 16577781975)) (node (node (lf 15637880969) (lf 1116999922186387510) (lf 15637880969) (lf 15637880969)) (node (lf 6912925775) (lf 7527136373262611120182) (lf 6912925775) (lf 6912925775)) (node (lf 893029) (lf 6494001588452941152268) (lf 893029) (lf 893029)) (lf 8121098305))) (node (node (node (lf 13490004103) (lf 3375425) (lf 13490004103) (lf 13490004103)) (node (lf 132503030849709) (lf 117659287601196) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 828747552983023628) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057823917) (lf 7969732112650693017622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 15033172046) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 1062940781927301158) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 7969930289725995352120) (lf 16309182643) (lf 16309182643))) (node (node (lf 417827) (lf 100066497314846) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 1135039055815114782) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 9002758780282980319240) (lf 14832738461) (lf 14832738461)) (lf 8121032793)) (node (node (lf 26941055131661) (lf 109964249645128) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286921) (lf 900825483825446976) (lf 5973286921) (lf 5973286921)) (node (lf 7047274535) (lf 9002947933666353479692) (lf 7047274535) (lf 7047274535)) (lf 3178761)))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1135030262339436640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 8855392028460266979400) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860028488) (lf 6789140487533087719438) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112710479093899) (lf 3457359) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1044920335231418382) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 9076734915458884042774) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825393685) (lf 10940022812) (lf 3825393685) (lf 3825393685)) (node (lf 66524816023607) (lf 7527046286976412385308) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930377) (lf 1071971070926241872) (lf 136904298930377) (lf 136904298930377)) (lf 136905641205941)) (node (node (lf 10847144912192639614982) (lf 1080971124496269356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228309039) (lf 8855256906177794457646) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 9003074032256896827400) (lf 15101305041) (lf 15101305041)) (lf 1121530463204868280))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (node (lf 91277957943849737030778894) (lf 10469621788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871693) (lf 9298276029010826690656) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 8781623034677966864398) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593105863866925062) (lf 3440987) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859493557) (lf 136351656640566) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269854716114) (lf 792718756635082774) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129722695729) (lf 9002803831672416895012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286299) (lf 13690830883) (lf 1286299) (lf 1286299)) (node (lf 16711688377) (lf 95662746484766) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 6493884492663606050824) (lf 1810635) (lf 1810635)) (lf 113038991888536552793096246)) (node (node (lf 12416508041) (lf 954862087988478004) (lf 12416508041) (lf 12416508041)) (node (lf 12953526449) (lf 9297978767246163886132) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 6789077436038792790028) (lf 1892515) (lf 1892515)) (lf 16510730462))) (node (node (node (lf 2617434119) (lf 3506485) (lf 2617434119) (lf 2617434119)) (node (lf 1450033) (lf 15033171998) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 972862740790706184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 8707691946493453205524) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 131954818023496) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 936838890701586468) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 7969786164642314584102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399822) (lf 16912769148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 1080973869248479262) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 8707529810309797806088) (lf 6241820701) (lf 6241820701)) (lf 2039929)) (node (node (lf 1044936279761125512) (lf 918841539252813888) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1468229558850879494) (lf 9150449851752004452406) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 827429) (lf 6789194529629104635916) (lf 827429) (lf 827429)) (lf 1729448235124916288))) (node (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 138550008840236) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 1062926485121359884) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 6789194535126662774806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 117661971955796) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769429) (lf 936845489918836784) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867093) (lf 8560262128882793775160) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1466531) (lf 116561319460894) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 7379508371979579588652) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 8560081958509419560968) (lf 6510338127) (lf 6510338127)) (lf 113643491687329514818043960)) (node (node (lf 59927477755949) (lf 1008918479804039244) (lf 59927477755949) (lf 59927477755949)) (node (lf 7047159881) (lf 9298077853035035983936) (lf 7047159881) (lf 7047159881)) (node (lf 974951) (lf 5534689832924518449166) (lf 974951) (lf 974951)) (lf 3326217))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 90673421238057828838834188) (lf 136352529055822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 8855446067257749012544) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 9002677718788222386190) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3162439) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 698139315632504846) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368016167084) (lf 8781442895090918227990) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 1098975076504469552) (lf 8120967257) (lf 8120967257)) (node (lf 112434528969722038816768052) (lf 8707836094666878156880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414894044026257412) (lf 783720896249823267) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 9150404810258172526636) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 8560117987306438590472) (lf 15101321431) (lf 15101321431)) (lf 136905775456441))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1135039060579942512) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 9298239987019668127816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145189) (lf 9002749776382260445198) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 131953475846196) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241853525) (lf 698140415546802196) (lf 6241853525) (lf 6241853525)) (node (lf 1080995317913796782) (lf 8707908120375079010326) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3825377289) (lf 11678277678) (lf 3825377289) (lf 3825377289)) (node (lf 8120705081) (lf 9150404801462079504412) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867454554312) (lf 1062977065811017832) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 134705544077493)) (node (node (lf 15503646887) (lf 900827139535339566) (lf 15503646887) (lf 15503646887)) (node (lf 1581247) (lf 900815588220796974) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 7969633027961332547596) (lf 942181) (lf 942181)) (lf 8389566573))) (node (node (node (lf 11074117765) (lf 3522861) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 138548935098396) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 130852286586990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 6125057704176870785044) (lf 16040943787) (lf 16040943787))) (node (node (lf 11678113926) (lf 3375457) (lf 11678113926) (lf 11678113926)) (node (lf 134702322458773) (lf 116561118134336) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854716052) (lf 972859991139221526) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129454063665) (lf 8560226089090658467876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164998020038606868) (lf 14228414548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 1008906378532012062) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 5534662808028219293704) (lf 1728715) (lf 1728715)) (lf 16712130775)) (node (node (lf 15637815461) (lf 1135014320561684532) (lf 15637815461) (lf 15637815461)) (node (lf 1459221260487196744) (lf 8855355988668131672116) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1990819) (lf 6789140486433576091660) (lf 1990819) (lf 1990819)) (lf 8389599345))) (node (node (node (lf 11208302727) (lf 3178809) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430828) (lf 98967589650476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 1107970729612066824) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 9002983966861419020308) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3557007381) (lf 3244397) (lf 3557007381) (lf 3557007381)) (node (lf 93694038668630720082395158) (lf 117661435084876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917878962176150) (lf 1062939682415673380) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1990771) (lf 7969822198936891752496) (lf 1990771) (lf 1990771))) (node (node (lf 15033958556) (lf 819744752848519196) (lf 15033958556) (lf 15033958556)) (node (lf 855787295240175770) (lf 1117004865827602462) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 6125057697579801018376) (lf 15101305037) (lf 15101305037)) (lf 66528440295513)) (node (node (lf 11745468587) (lf 1116998271643877440) (lf 11745468587) (lf 11745468587)) (node (lf 729161) (lf 963870381587415094) (lf 729161) (lf 729161)) (node (lf 15906676901) (lf 9076590794773249785868) (lf 15906676901) (lf 15906676901)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 1135023667417153620) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906121) (lf 9298239982621621616704) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 6789077437138304417806) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 3342663) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282405043) (lf 123156980039726) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 8707691947592964833302) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100065692762246) (lf 3506557) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 1044936279022436408) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664576213) (lf 9076843033735778336848) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15369412773) (lf 900827139401121836) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 7896107278036934131756) (lf 16980091053) (lf 16980091053)) (node (lf 6510321745) (lf 8707800026287440527368) (lf 6510321745) (lf 6510321745)) (lf 136905641107641))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 34637770711055) (lf 94568469331996) (lf 34637770711055) (lf 34637770711055)) (node (lf 7315529805) (lf 9298239989218691383372) (lf 7315529805) (lf 7315529805)) (node (lf 136905372803273) (lf 7969786151448175050766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828892453707914) (lf 3539285) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337380) (lf 109963377180726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 828747553519894548) (lf 7852433429) (lf 7852433429)) (node (lf 62129856913489) (lf 7674593222366639472676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275651919880) (lf 12215148598) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136901614297269) (lf 7822320292945868685340) (lf 136901614297269) (lf 136901614297269)) (node (lf 778323) (lf 1071986464089030764) (lf 778323) (lf 778323)) (lf 9150688575524852891828)) (node (node (lf 11879637157) (lf 1080971124630487086) (lf 11879637157) (lf 11879637157)) (node (lf 1581121) (lf 8855355985369596788782) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 6493920523659648335884) (lf 1925349) (lf 1925349)) (lf 139104597410012))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 131404458745999) (lf 12214255646) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376005711) (lf 698139315229851656) (lf 6376005711) (lf 6376005711)) (node (lf 59930564993069) (lf 8707601874500905631764) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 136352327729216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401623) (lf 1098963531296833558) (lf 5973401623) (lf 5973401623)) (node (lf 132507192107185) (lf 9076734923155465437220) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12684861581) (lf 15033720928) (lf 12684861581) (lf 12684861581)) (node (lf 1007667) (lf 1080969471201902622) (lf 1007667) (lf 1007667)) (node (lf 1810525) (lf 5534689829625983565832) (lf 1810525) (lf 1810525)) (lf 136905775308983)) (node (node (lf 12416589961) (lf 963877534855512118) (lf 12416589961) (lf 12416589961)) (node (lf 1459221260487196676) (lf 9298239976024551850036) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7852597349) (lf 8707601870102859120652) (lf 7852597349) (lf 7852597349)) (lf 8389533761))) (node (node (node (lf 747680011046158471) (lf 3473723) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1369155863667154988) (lf 112161729380396) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843418185) (lf 738675560435449868) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 6125057705276382412822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 3195253) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 138552156323916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 936839992360697894) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 8560262124484747264048) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 107213926793246) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 1080981565829988382) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 9002749773083725561864) (lf 16980353237) (lf 16980353237)) (lf 8121131065)) (node (node (lf 15772016811) (lf 918844280247222307) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 9150666024534118629430) (lf 7047094345) (lf 7047094345)) (node (lf 7449944167) (lf 7969930265536739541004) (lf 7449944167) (lf 7449944167)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 1080987068958376032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127557845983368) (lf 963880277192065096) (lf 127557845983368) (lf 127557845983368)) (node (lf 13282160193960349040712) (lf 9076473702282449567758) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797112474035109892) (lf 3457357) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 828747553117241358) (lf 16309199059) (lf 16309199059)) (node (lf 110620845065368920025317422) (lf 8560226081394077073430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117659959222406) (lf 3277185) (lf 117659959222406) (lf 117659959222406)) (node (lf 3825655861) (lf 138554572243056) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493385) (lf 1107986673805738040) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104933028053) (lf 9076843038133824847960) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368103) (lf 107213927071788) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 9150503889449974857772) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 8781623031379431981064) (lf 15101321433) (lf 15101321433)) (lf 1121531563521802424))) (node (node (node (lf 106501) (lf 3211559) (lf 106501) (lf 106501)) (node (lf 91277957880799342247591950) (lf 105563585773596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 9150593984532266614870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 9002839848374808018958) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43432789794827) (lf 3539287) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007239381) (lf 1071941933398343700) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856716849) (lf 7674638258362913259556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 13422362659) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 900814488306286622) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 5239505895649074839560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440148023)) (node (node (lf 12416589991) (lf 900818892459933748) (lf 12416589991) (lf 12416589991)) (node (lf 12953575601) (lf 9298276001523035996206) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 6051207673089068548108) (lf 1925351) (lf 1925351)) (lf 1139544861982818492))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 639006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302214671) (lf 792718755695558664) (lf 5302214671) (lf 5302214671)) (node (lf 59930162339885) (lf 9002803822876323872788) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161207443) (lf 3342691) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 116561655005256) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667543) (lf 828752501791981604) (lf 7986667543) (lf 7986667543)) (node (lf 132507057856721) (lf 9003056033251550101540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551816850382935736334) (lf 16107724912) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548459) (lf 109956397858846) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 6789068426640514777096) (lf 6510321693) (lf 6510321693)) (lf 16577781943)) (node (node (lf 828759099600830600) (lf 1135007172595253302) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839118343) (lf 7822284278442500816950) (lf 5839118343) (lf 5839118343)) (node (lf 7315693605) (lf 7969741114352389636108) (lf 7315693605) (lf 7315693605)) (lf 8120967233))) (node (node (node (lf 13490004101) (lf 3408193) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 123156845821996) (lf 12953460911) (lf 12953460911)) (node (lf 12396716473473078771784) (lf 936833944040112140) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091597) (lf 8560027923010472411158) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954848892909928580) (lf 3277175) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 16107044942) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 1071947981182058534) (lf 6510288983) (lf 6510288983)) (node (lf 1108019665060905138) (lf 8560226100085774745656) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1351843) (lf 107214597963806) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 1135043453861691422) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 6789194527430081380360) (lf 16980353181) (lf 16980353181)) (lf 8121032761)) (node (node (lf 26941055082509) (lf 1080973872671359048) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028745) (lf 918839882334961728) (lf 7047028745) (lf 7047028745)) (node (lf 7986864231) (lf 8560262104693537964044) (lf 7986864231) (lf 7986864231)) (lf 3211529)))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1135030264486920288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181295691) (lf 9298113886230101524552) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803303) (lf 7674584203072756809742) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835723) (lf 3178833) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 12080234548) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 1062934733740933134) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 8560262110191096102934) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972877333) (lf 13087506460) (lf 5972877333) (lf 5972877333)) (node (lf 8120639543) (lf 7379508363183486566428) (lf 8120639543) (lf 8120639543)) (node (lf 1008925627905638600) (lf 1107999867945271376) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905641074869)) (node (node (lf 12282355879) (lf 1116987276527599660) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 9297978763947629002798) (lf 4228309023) (lf 4228309023)) (node (lf 15101272273) (lf 9003083039456151584776) (lf 15101272273) (lf 15101272273)) (lf 1024123))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510375) (lf 116558702215196) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 9298276037806919712880) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 6493929535256949604372) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 3473755) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 138550679928886) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217428) (lf 828747553654112278) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584194609) (lf 7674674287159932289060) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269907) (lf 13691543628) (lf 1269907) (lf 1269907)) (node (lf 1116998273120780468) (lf 900818886352863262) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810587) (lf 7969624018563054534664) (lf 1810587) (lf 1810587)) (lf 16712130803)) (node (node (lf 15637880999) (lf 1080962877555081268) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 9150449850652492824628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 7969669056758351577100) (lf 1990891) (lf 1990891)) (lf 16510730430))) (node (node (node (lf 188423) (lf 3359031) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 16107044894) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1044920334828765192) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 9002839851673342902292) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946329107) (lf 3260777) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508519) (lf 136352864600136) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653084887) (lf 972867689868099620) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587504) (lf 8707800042780114944038) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 86441664369572064459407374) (lf 16913031292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 1135017065582231582) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 8781316786604770230280) (lf 8389369933) (lf 8389369933)) (lf 8121147509)) (node (node (lf 1044936280432230536) (lf 1008911880586788928) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1468229559387750406) (lf 9298023804341949300790) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 15906709733) (lf 7969786150348663422988) (lf 15906709733) (lf 15906709733)) (lf 3162371))) (node (node (node (lf 80396297311661228071944203) (lf 3195205) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174686381) (lf 98967723868206) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 1062934733606715404) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 7674638250666331865110) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519248516) (lf 3449251) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418967) (lf 123159530176596) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 972874286937866288) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 9076770962947600744504) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351717) (lf 117660831105054) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 8707655911099364409352) (lf 6510338079) (lf 6510338079)) (lf 136905775554793)) (node (node (lf 59926672416781) (lf 1080976073842098252) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973286921) (lf 1080969471202017344) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 6051198666989325418510) (lf 7986798631) (lf 7986798631)) (lf 3457291))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3293455) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 130304007577771) (lf 138551552344142) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668971721) (lf 9150593972437638709312) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 9076464695083194810382) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 11677581358) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 698140415144149006) (lf 131956429430988) (lf 131956429430988)) (node (lf 8855504637150434525356) (lf 7674674279463350894614) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838921751) (lf 3416479) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 1107982275759226928) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 9002983999846767853648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12148121765) (lf 783720904101576748) (lf 12148121765) (lf 12148121765)) (node (lf 12685058205) (lf 9150449846254446313516) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 9002839845076273135624) (lf 1843423) (lf 1843423)) (lf 136905775325369))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 1135043456478969976) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 9298276015816687157320) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 9076536752677232869390) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907278172292) (lf 3391829) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 136351522422836) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852466261) (lf 738675560972320788) (lf 7852466261) (lf 7852466261)) (node (lf 1974385) (lf 8781695096670051434518) (lf 1974385) (lf 1974385))) (node (node (lf 5972860937) (lf 13087653934) (lf 5972860937) (lf 5972860937)) (node (lf 11511308769138242404404) (lf 8855301932278463594524) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778333) (lf 1071984265065775208) (lf 778333) (lf 778333)) (lf 9298276040563618513108)) (node (node (lf 15503515783) (lf 918841538044854318) (lf 15503515783) (lf 15503515783)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 8559928838321111941132) (lf 827427) (lf 827427)) (lf 114852565098911132447113276))) (node (node (node (lf 11074183301) (lf 3359023) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 11543085086) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 135250333098102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15772246187) (lf 6493992585651732906004) (lf 15772246187) (lf 15772246187))) (node (node (lf 95667109314694) (lf 3408225) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 117660629778496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1044920335768289302) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 8707800041680603316260) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164998020038606860) (lf 14228676692) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 1080963973643681822) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 7674485120582419595272) (lf 1728667) (lf 1728667)) (lf 16712130743)) (node (node (lf 12416491657) (lf 878307492667850806) (lf 12416491657) (lf 12416491657)) (node (lf 1459212463857270788) (lf 9298077846437966217268) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 8929278100447367282850) (lf 7674584201973245181964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8389599329))) (node (node (node (lf 10134610055) (lf 3277113) (lf 10134610055) (lf 10134610055)) (node (lf 1369155862660497452) (lf 100067101294636) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843434569) (lf 698136016963354636) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 8707908119275567382548) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704491029) (lf 3162479) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 123158993305676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 1071946881670430756) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986913395) (lf 8560118009296671146032) (lf 7986913395) (lf 7986913395))) (node (node (lf 15033958556) (lf 954852741669879836) (lf 15033958556) (lf 15033958556)) (node (lf 1548349) (lf 1135019264605519902) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 7674584199774221926408) (lf 16980386013) (lf 16980386013)) (lf 66528440295481)) (node (node (lf 11611234443) (lf 1116999922857476160) (lf 11611234443) (lf 11611234443)) (node (lf 860233) (lf 8265105215404137693238) (lf 860233) (lf 860233)) (node (lf 16443547813) (lf 7674674273965792755724) (lf 16443547813) (lf 16443547813)) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 1008923977362178134) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557846040777) (lf 9298276011418640646208) (lf 127557846040777) (lf 127557846040777)) (node (lf 66528037642313) (lf 7969669057857863204878) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957888517) (lf 3375437) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148170899) (lf 131953073193006) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 738668412469018638) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 9002839852772854530070) (lf 1957999) (lf 1957999))) (node (node (lf 117657878806662) (lf 3539325) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653869361651826838) (lf 136354475212896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1062950677531951160) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 8781713142954398154832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413499013) (lf 918828892922937388) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 8855337969871575646252) (lf 16980091037) (lf 16980091037)) (node (lf 6510288977) (lf 8781587002582412951560) (lf 6510288977) (lf 6510288977)) (lf 136904835801273))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448781) (lf 9298276018015710412876) (lf 5436448781) (lf 5436448781)) (node (lf 16712081641) (lf 9002803819577788989454) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 972862741596012564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 7969741127546529169444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056277933637652) (lf 13087719478) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953526455) (lf 7822338307344378200092) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 1099008061853302892) (lf 778315) (lf 778315)) (lf 9298262528114529304756)) (node (node (lf 12416508069) (lf 1116999921649516590) (lf 12416508069) (lf 12416508069)) (node (lf 4362543153) (lf 9298077843139431333934) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 7674512144379207122956) (lf 1990885) (lf 1990885)) (lf 139104597409980))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1543577607) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 12885426206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449747535) (lf 698140414741495816) (lf 7449747535) (lf 7449747535)) (node (lf 68727060930637) (lf 9002749779680795328532) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667603) (lf 1107970730551590934) (lf 7986667603) (lf 7986667603)) (node (lf 132507192074449) (lf 8560262117887677497380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832345229) (lf 15033983072) (lf 14832345229) (lf 14832345229)) (node (lf 94905178124558540946620442) (lf 1116998268757737502) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 6051198663690790535176) (lf 6510321749) (lf 6510321749)) (lf 16577880279)) (node (node (lf 15637881009) (lf 1080963977066709046) (lf 15637881009) (lf 15637881009)) (node (lf 5839118409) (lf 9298276004821570879540) (lf 5839118409) (lf 5839118409)) (node (lf 860261) (lf 9002749775282748817420) (lf 860261) (lf 860261)) (lf 8389402689))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 11543363628) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 747682759690207244) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 6493992586751244533782) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516339626117) (lf 3277173) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 14227767374) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 972868789379727398) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 8707836077074692112432) (lf 16577880275) (lf 16577880275))) (node (node (lf 319523) (lf 98966985670686) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 1117010363385823262) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997)) (lf 66528306077785)) (node (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 9298239977124063477814) (lf 5436416009) (lf 5436416009)) (node (lf 7986815079) (lf 8560226075896518934540) (lf 7986815079) (lf 7986815079)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 1117015863829921888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766045320) (lf 1080973869248528456) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13282196222757368004680) (lf 6125057700878335901710) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9887797121270128132100) (lf 3539277) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 936833944174329870) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 8781587010278994346006) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870385950048390) (lf 3342721) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930389) (lf 1044949473161969744) (lf 136904298930389) (lf 136904298930389)) (lf 139104933028021)) (node (node (lf 10847144912193109418018) (lf 1008900885470511148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592303) (lf 963864884029276204) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 9002983960264349253640) (lf 15101321425) (lf 15101321425)) (lf 9187586568371679461560))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 109961632350236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323595) (lf 9150666047623862812768) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 8707800029585975410702) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510599237781) (lf 738675561106538518) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584194665) (lf 7969786163542802956324) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 13423108168) (lf 237595) (lf 237595)) (node (lf 136902151184565) (lf 963864884028997662) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827037) (lf 5534653800828964536328) (lf 1827037) (lf 1827037)) (lf 65428660084791)) (node (node (lf 11879637129) (lf 900827139937992756) (lf 11879637129) (lf 11879637129)) (node (lf 12953559225) (lf 7084369478396991160372) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 6124994649384040972300) (lf 1990887) (lf 1990887)) (lf 16577847519))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 14227767326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 828747552714588168) (lf 6375989263) (lf 6375989263)) (node (lf 68726792233005) (lf 7674674278363839266836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3178857) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 117661166649416) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 936838887815544859) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057660081) (lf 9076843009546522525732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960965571011592206) (lf 16644333688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548443) (lf 954873077803057182) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 7674512142180183867400) (lf 6241820749) (lf 6241820749)) (lf 16577650871)) (node (node (lf 1044936280432230564) (lf 1135014320695902262) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1468229559387799624) (lf 7896071254737473241142) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 958565) (lf 8560036924712169029644) (lf 958565) (lf 958565)) (lf 7584096321))) (node (node (node (lf 109960357789828) (lf 3440961) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174686383) (lf 131952938975276) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078755400) (lf 972862741059141644) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091565) (lf 7674593214670058078230) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519248530) (lf 3309943) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669463) (lf 16643981390) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 1098969578946330662) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 8707800052675719594040) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 109964249595934) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 6715398563727063498796) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 7674638242969750470664) (lf 1826911) (lf 1826911)) (lf 8120901689)) (node (node (lf 59926672416805) (lf 1080973874818842696) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094345) (lf 8855355995265201438784) (lf 7047094345) (lf 7047094345)) (node (lf 909415) (lf 8707836057283482812428) (lf 909415) (lf 909415)) (lf 3227913)))) (node (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1117024659922944112) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 8265105225299742343240) (lf 5302214667) (lf 5302214667)) (node (lf 16175145191) (lf 7969732108252646506510) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049477) (lf 3211601) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 116560312827956) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 1071941932995690510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 8707836062781040951318) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825393673) (lf 1335326) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 7527082315773431414812) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867454570708) (lf 1044953871208480856) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 139104664461525)) (node (node (lf 11745419399) (lf 1116999921515298860) (lf 11745419399) (lf 11745419399)) (node (lf 4228243487) (lf 8855301942174068244526) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 5534662810227242549260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1007731))) (node (node (node (lf 10000343173) (lf 3375405) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221931) (lf 117658213859356) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472298815690) (lf 85221547401228) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 6789077440436839301140) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597698182) (lf 3490139) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 936833944711200790) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 7969822192339821985828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269899) (lf 13691805772) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 864791188308672542) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8559919828922833928200) (lf 1827027) (lf 1827027)) (lf 136905775538391)) (node (node (lf 15637733513) (lf 1080971125033140276) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 8559964867118130970636) (lf 1925315) (lf 1925315)) (lf 16510599358))) (node (node (node (lf 319495) (lf 3408183) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 16643981342) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 1062934733338279944) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630434348) (lf 8560226080294565445652) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 29139004465171) (lf 3309929) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 138551887888456) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 1044925280483049499) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919390896) (lf 8560262118987189125158) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15101075613) (lf 774708756574732316) (lf 15101075613) (lf 15101075613)) (node (lf 1466539) (lf 112155421147166) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 6789077433839769534472) (lf 6241755165) (lf 6241755165)) (lf 66528440393817)) (node (node (lf 1044936280432214152) (lf 1008913531800387648) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1468229559387799558) (lf 7896125297933001785398) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16443580645) (lf 8560081960708442816524) (lf 16443580645) (lf 16443580645)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607917) (lf 100067235512366) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1071941932861472780) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307497500845) (lf 7969786155846221561878) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1044931880975925296) (lf 5973385289) (lf 5973385289)) (node (lf 66528305913909) (lf 8707908139066776682552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10773132750418740527108) (lf 131954482479134) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 7822230229749414133804) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 9002803816279254106120) (lf 6376054863) (lf 6376054863)) (lf 136905775554777)) (node (node (lf 59926403915789) (lf 1117004870861127756) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 1116998268757852224) (lf 7047028745) (lf 7047028745)) (node (lf 843815) (lf 6789068429939049660430) (lf 843815) (lf 843815)) (lf 3195149))))) (node (node (node (node (node (lf 1106053) (lf 3375385) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 1117009266760155220) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 9298167925027583557696) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 6051207674188580175886) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 116559910174766) (lf 3557187603) (lf 3557187603)) (node (lf 131956429430984) (lf 675618017685717006) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007368015970476) (lf 7969822184643240591382) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 972878684984377400) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641320661) (lf 8707908152260916215888) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11611185285) (lf 878297596391964716) (lf 11611185285) (lf 11611185285)) (node (lf 16980091061) (lf 900814488709169196) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 7969930263337716285448) (lf 1827031) (lf 1827031)) (lf 136905641238745))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 1135043458626453624) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448843) (lf 1135019264605536332) (lf 5436448843) (lf 5436448843)) (node (lf 16712016101) (lf 7969741115451901263886) (lf 16712016101) (lf 16712016101))) (node (node (lf 918820095354028164) (lf 3424597) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385237) (lf 747682760227078164) (lf 5973385237) (lf 5973385237)) (node (lf 62129856946225) (lf 6494001601647080685604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5973155861) (lf 12080930868) (lf 5973155861) (lf 5973155861)) (node (lf 106115288719541) (lf 9150449837458353291292) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1099005862830047336) (lf 761939) (lf 761939)) (lf 9298276040563618513076)) (node (node (lf 100617059360903) (lf 95668451000366) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564855) (lf 8855337970971087274030) (lf 1564855) (lf 1564855)) (node (lf 13060808272824844976162) (lf 8707502790911056789516) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 139104664527069))) (node (node (node (lf 738671712145571973) (lf 3457327) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 131403384971431) (lf 11677319198) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298815628) (lf 698134917183275016) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1071986469458493610) (lf 7674584206371291693076) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 123158187999296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254355) (lf 1062934734277804054) (lf 65426915254355) (lf 65426915254355)) (node (lf 132507192107241) (lf 8781587017975575740452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 14362632278) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 1116992771199516702) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 8559928836122088685576) (lf 1663131) (lf 1663131)) (lf 136905775440087)) (node (node (lf 15637880997) (lf 900827140072210486) (lf 15637880997) (lf 15637880997)) (node (lf 1459221259950292996) (lf 954862082686828596) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (lf 8389599297))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333678124) (lf 105564659515436) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192783) (lf 698139315498287116) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 9003056024455457079316) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704687637) (lf 3285391) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 131955086458956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568621101206) (lf 792724804284579878) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577896691) (lf 8707691961886615994416) (lf 16577896691) (lf 16577896691))) (node (node (lf 1835200) (lf 1080953531236483100) (lf 1835200) (lf 1835200)) (node (lf 4362575925) (lf 117653516173342) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 7969732104954111623176) (lf 15101304989) (lf 15101304989)) (lf 8121131113)) (node (node (lf 15772000427) (lf 1135012670153392192) (lf 15772000427) (lf 15772000427)) (node (lf 598025) (lf 8855401025763917086774) (lf 598025) (lf 598025)) (node (lf 1099008067021611172) (lf 8560117989505461846028) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 1080981571400237142) (lf 130303739076749) (lf 130303739076749)) (node (lf 118761216090248) (lf 918844280381472840) (lf 118761216090248) (lf 118761216090248)) (node (lf 108807751488355205487820872) (lf 8559964868217642598414) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 136351119769646) (lf 16308936883) (lf 16308936883)) (node (lf 7718232147) (lf 747682759824424974) (lf 7718232147) (lf 7718232147)) (node (lf 62129856700463) (lf 9076626829067826954262) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117659959222418) (lf 3383707) (lf 117659959222418) (lf 117659959222418)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 1071957876786708536) (lf 136904298930391) (lf 136904298930391)) (node (lf 134706483601589) (lf 9003074071839315427408) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 9298059827641410191404) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600517712) (lf 8560262102494514708488) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1121531563521933528))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 98966515908636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1135023662652096590) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 7969822180245194080270) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828892453707908) (lf 3408215) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593222676) (lf 12214452278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 1044920335634071572) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211025) (lf 8560036937906308562980) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056277933637640) (lf 12886237248) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 136902151184567) (lf 9150666010240467468316) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007711) (lf 1108015261108060268) (lf 1007711) (lf 1007711)) (lf 9298276040562678857908)) (node (node (lf 11208532105) (lf 1135014320159031342) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238779568176) (lf 963865983540903982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 8559955859918876213260) (lf 1876163) (lf 1876163)) (lf 139104597278908))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 13422362654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465167) (lf 738675560167014408) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930605) (lf 6789194534027151147028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3195235) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 112163608428616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151127) (lf 747687708499165220) (lf 5839151127) (lf 5839151127)) (node (lf 132507192074417) (lf 8707908128071660404772) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506572181645) (lf 16107044899) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 1135012667535654942) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 6124985639985762959368) (lf 6510321741) (lf 6510321741)) (lf 16577880247)) (node (node (lf 15637815433) (lf 1080971125167358006) (lf 15637815433) (lf 15637815433)) (node (lf 6912925769) (lf 7379562420672666271798) (lf 6912925769) (lf 6912925769)) (node (lf 7047258149) (lf 9076536751577721241612) (lf 7047258149) (lf 7047258149)) (lf 8121098337))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 792718755963994124) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 7674584207470803320854) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136348821) (lf 3342709) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505339063) (lf 14362001486) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 1044926383417786406) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880243) (lf 8781623053369664536624) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 107214463729694) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 1117024657037197342) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 7969741112153366380552) (lf 16980353229) (lf 16980353229)) (lf 66528305946681)) (node (node (lf 1417261) (lf 109962102161480) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 9298276005921082507318) (lf 7047159881) (lf 7047159881)) (node (lf 860263) (lf 8707800028486463782924) (lf 860263) (lf 860263)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 1117015865977405536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 1135017065582280776) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 6493992582353198022670) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95118293049483) (lf 3408207) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 972862741193359374) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 9002947939163911618582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675913) (lf 138551552344099) (lf 1543675913) (lf 1543675913)) (node (lf 4362543159) (lf 85767141703708) (lf 4362543159) (lf 4362543159)) (node (lf 136903762026697) (lf 1062963871671484496) (lf 136903762026697) (lf 136903762026697)) (lf 136905641205973)) (node (node (lf 10847144907794593103878) (lf 1080958479508570156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 9150666019036560490540) (lf 4362592287) (lf 4362592287)) (node (lf 15101305049) (lf 8781713103371979554824) (lf 15101305049) (lf 15101305049)) (lf 1121531562716496056))) (node (node (node (lf 172037) (lf 3260711) (lf 172037) (lf 172037)) (node (lf 91277957943850287122137102) (lf 112160655638556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 9298240000213807661152) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 8560262105793049591822) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067773902854) (lf 3391835) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702322573461) (lf 131953610063926) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 747682760361295894) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 8560081973902582349860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 13423370312) (lf 253979) (lf 253979)) (node (lf 16711622837) (lf 900815587817930782) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 6124949611188743929864) (lf 1810643) (lf 1810643)) (lf 13798705064518622167094)) (node (node (lf 15637815463) (lf 918841538447507508) (lf 15637815463) (lf 15637815463)) (node (lf 12953559217) (lf 9150404814656219037748) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 6493929530858903093260) (lf 1892547) (lf 1892547)) (lf 16577847487))) (node (node (node (lf 122887) (lf 3424565) (lf 122887) (lf 122887)) (node (lf 8781505959233624260750) (lf 14362001438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449731087) (lf 936833943771676680) (lf 7449731087) (lf 7449731087)) (node (lf 110016824881924623630630988) (lf 7969822183543728963604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170178103) (lf 123158724870216) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804250415315) (lf 936838892849070116) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 6789194543922755797030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399830) (lf 16644595832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 963880277192015902) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 7969660047360073564168) (lf 8389369941) (lf 8389369941)) (lf 9150697582724241866934)) (node (node (lf 1044931881714614408) (lf 900827140743299136) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1468220762757857286) (lf 8855301946572114755638) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 7852564517) (lf 8707610877302113878028) (lf 7852564517) (lf 7852564517)) (lf 1729450434685173824))) (node (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 132504104607919) (lf 136350985551916) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 1044920335097200652) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 7969741119849947774998) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3342711) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 16912449614) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 828759098861748272) (lf 8120901719) (lf 8120901719)) (node (lf 66528306159701) (lf 9002947957855609290808) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400995) (lf 13086867486) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 783720898397323308) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 7969786148149640167432) (lf 6510338135) (lf 6510338135)) (lf 66527500640313)) (node (node (lf 33538393350157) (lf 1117002671837872200) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416009) (lf 9150503900445091135552) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 8707908114877520871436) (lf 7449927719) (lf 7449927719)) (lf 3293449)))) (node (node (node (node (lf 1335443) (lf 3473695) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 1117024662070427760) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 8855401035659521736776) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 8560027918612425900046) (lf 16712016103) (lf 16712016103))) (node (node (lf 112710479093893) (lf 3244369) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 117659824472116) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1098963530759962638) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 8781623039076013375510) (lf 16040943791) (lf 16040943791))) (node (node (lf 5972877321) (lf 11544059948) (lf 5972877321) (lf 5972877321)) (node (lf 66524816023605) (lf 810733700068573212) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117012018962530504) (lf 1062968269717995608) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 139104664461493)) (node (node (lf 15503581351) (lf 1135001675037114412) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 9150449847353957941294) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 6051171644292049518604) (lf 843877) (lf 843877)) (lf 1007723))) (node (node (node (lf 11074084997) (lf 3391789) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 131951865233436) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769868) (lf 90170356359204) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726059) (lf 7674521155976508391444) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3539291) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 112163071557696) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109332) (lf 972859988789911574) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584161873) (lf 8560118002699601379364) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286173) (lf 1335374) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 918834384642424862) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 8707493781512778776584) (lf 1827019) (lf 1827019)) (lf 136905775538359)) (node (node (lf 12416589989) (lf 1116991674574110772) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 7822320306140008218676) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 9002686724887965515788) (lf 1925283) (lf 1925283)) (lf 15973728446))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 16912449566) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 1071941932593037320) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 9002947938064399990804) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46731190509587) (lf 3342697) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 13690847308) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 1044925283906158628) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 8781623047872106397734) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1573020) (lf 878297595318222876) (lf 1573020) (lf 1573020)) (node (lf 1466523) (lf 963882476215304222) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 7674521149379438624776) (lf 8389369885) (lf 8389369885)) (lf 8121147497)) (node (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855355989767643299894) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8707655913298387664908) (lf 15638241445) (lf 15638241445)) (lf 3195139))) (node (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 105564793733166) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653896) (lf 1098963530625744908) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 8560081966206000955414) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838659603) (lf 3219847) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1062946279485440048) (lf 8120901717) (lf 8120901717)) (node (lf 68727329169461) (lf 9003074058645175894072) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348923200854310916) (lf 136352529055774) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 8855247897879028072492) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 7674674271766769500168) (lf 6376054815) (lf 6376054815)) (lf 136905775554745)) (node (node (lf 90673421238059478307651620) (lf 1135019269370642508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 8855392024062220468288) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 7969660050658608447502) (lf 16040927463) (lf 16040927463)) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p30846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144016806f0fee230441c87f910de222c0b685fd05be3b2c81281991cde0b4431cc5fd0ff221bc44583db09a3131408742df8bfa05b4028878120de39bc83887f705be2304168883903310b7e30085fd02da336466a87f30ff21fdc82e906b11fe21bc46086a51d66233c475888b122a20e47f683db20c206640cb84d10dc61b9c16e82df0446087c11285a71d9218e422c88990f4623a438087d710d60d9c1a6506f89be41bc83bc2f5021d41be2fe816d00a241bc1689075833241ce41888fd0fe241c6016806ea0df3aec26f81230222416e0658e46a0b33b0482d87751d764164831c1bb1d554166760906520c64162836c1cd1d6541ae30085fd02da1fcc3fc87f720ba23fc43788c10d9e233c44588391d8e418431b86e30b4d418e3ba8ebb05ea049483150698446065a830c16d0bfa06641ed82d1098a1d5a82dcec520ae416c755906120c9419e10e80c4a0bb17f40b687f30ff21fdc47f886f1182233c445883907b6065c262821d20ba1d5a832c5fd02da3b040288ecb20a22224460883903320b4417081251cde418e7b18e46a0c31e0c56d862f039a2c4435d8eb2a0bf222481e8196a0bb16ec37186a30b4e18dc763505b8376415a82cc11f1cdd415e760905582523aea829c14900823eca828c5f909920f6a827c889118223743b8860ea09b0494723504b8ece3b22824c2f509be043a823c6050ece40547645045820a0f6a821cf531109410608e8e6ea07f1d5c3028f9ea07b230441c5037911240dc307503b8a7e10f281cc75f1d95136626e84d90a9140de46088dca06b18541ec90339f8e2352818c225032d40be2dd8724a05b175425283c889cf1a7c2e244e589ca14f4273502b894e0f22814c3b902bd409e01580271b8940962fc84d307b50c3646087f686170c2c1ab830ca04700ec7ff50218e4a0a3c345501782da405a80fc835203b23c4401501b8016001c0855019800e043280bc5f100b2066280ac6e70efe1d5a167c7430e8a043a165c2cf06a20b2a809c53502270e9c3de410f8226004c087472f8e8a3e22394c0cb01e11a2e39785ad0e511a1e34585ab0d0d40461a787bea01f11dc2b18446908323a4420484390ee210a177c5ef0c290bb617782ed06c540361d28304a017170c011500981960432803c7731c6d401643788de82ff05ac01881fd02fd400e37090018c761a227ffc07d01513ff60ba8ffb8c1206a27cec3a11f39217e47d885e9ff304f409c80a68927124c3794ff780fa02f27fac17703ca008a7e7c0511f9d3fce16d81989fe308743514fef802a17127f6c5fd07b13fae03b80be9fd301741ed48ed9056239c4764fe785160d8a7f2c1750c0e17127f1c0c30fe13f861118a849fbf3f7c55386f915393f7e37d86fd1601209e03788271fbb23fc3f94fdb91b23f66478884e9faf184c0cb8fd581862352450c8c111413f4e47e884a9fa33f1c44d4fcf87b23f36037888311fa1fc27e5c1e30499241e48388a791f6229a7e4c16d1062220c0cc873307b523e60b58f4b03051fa63f488f89f8f23f44414fc58a76151c21f4fc382d605fa7e0c06100e93efe12686a29f7b17341fa83c69f771a8c0f183629f7308141b146e98dd215227dbc5cd07f218527dac7210f5d3ece06580f2815702ac00480ae9f63161c3aa87bc9f5f1eec17982549f5b04dc1cd810102ad3eae09b839d016a05627d4c62b08f21b827d3c3a31f4b1cec3de4fa38e3a1c2c2e24fa1874616143de8605070215943d8863b1f293e7e2c28f9a9f3b078c13782529f370e8c3df4f9989aa3d3c40e4f978ade1ec27cac7af0f621b9c2f085c481f709dc36d40f581ea002c07d4f938032004c05e47e1800a1f843ef4f918c82108a7c7c73b0f7a14f4379480b91f6202a7c6c3a90f813e2e2e7817e9f130e9c3dd4f87896e14727c2c37f02c13e0e086801901793dbe0b3856702bd00060008f6e9f030a4c1b14f7f85160c1a7bec387071606427bdc8fd11a93de606581109eef239c43248e591fa23927bacc9d0a9121fe460887e9ee723fc4134f71819a0d8a417c045058603da3f3c7e7105d021609e80849edf173430a8f6d9e8a0f227b5c18700453d861d083ba90333d8440c4f698fd6207a7b3c0bd0032042a7b2c17503513d8e065810a9ec3243c4614f5f8ad212ea7aec56308ee10fa7adc87d0fff23c43ff48e391e2238a7acc6e70e493d5e2b1843e9eab15941c387b09ea723fc43d48ad921e22b27a8c80f11891fae3f58898907f241441f4f4f8fd222c27a6c27307753d2e43f88c110593d2642b88fb10213d1e19c86310f2d3d1643d88ff11ad3d0e09e80bc9e83097c54048158b4e20544704f3f8c761a0a79ec1e3049d242e30086328cfb078c33e818904251fb63f6890a9e7705dc0bc83629e73078c10b4f259e4a2b6279bc353049d3cd61c988cc9e6721cc407c905101d3cc60c283830421215648288549e5f0ef41df85489e5b24dc49a80229e57123426a4f2983c60e0c1b14f27826a157c0a14f2584c229a2791cad1016a293a3f7c7ef115a1352466c28505c9030e47e88308183030400880c28fbb1f7446685a6908f23a44234845921e2112790c4910979240e48289029e3f21c478ec90f1031208646588209e370e0c109481591fa23323f6c7ed10293c6653b808f15d13c5e09b857b072e055a78ac41f0879) (ReplayFast.packedGroup 6 0x28c07948eb8bba23aa81ec457211642624e8c1bb0f4f012475d87a700c2018c73789d1207a3aac73787811fe63b2a4e8cebb00c239bc81e840b00c63aac75d80611cde0b6402f8e1b039e3acc5558adb04460c845408a97051640323d3cebb1aca416475d80490f4e01a475585fd02da00b403789d10fee3b2c46084df10723fac84ec2d1021d426e2ed863b0d8e1a1283dc7a920f542662fa845707b1425e2dd86a2a12b0e1c162509385b23faa842c2d11ec5136e03a803d0232391a261c4b70a4507c60f88d651d86136c0e88631210912fe25f85370985421675d90851d82049c848ce47211f00f403a50858eb21e043c38ecb1d9217e437281bd1d56017416d82df107621bc47b8736a07b048476047df86fa084226dc1f11aca3b0c0e88ebb037a073c7558eb300ba17f4842840b00e63b0409081271cde391c065908f12aa255c01190911b8a1f7c70d903d1ec6136c44450919d663aac0a4807d00fe386c1118a8f049a0e840af508f8bfa017418d84f71fd63f241ed50859d762b6c03a831b06460c8401e908515553ee67f582df05a23ee4765508d87b2422e05c901d110d421e2d586a28fbf17f402e816d044601e40cb8833107623fc43787df11160f6c2629009021a391c063802f0009421654b8abd05160dec1625083832e09a47e9cfd3106141fe1a9824ca0eb00ec03a506f85b206623d4c4b70f5141ae199815ea0cb0afc25b872a85bf05b416f465b8c6e196a82dc149014d415e0a4815e896b165c25a8522a08316dc2dc8022a07b0f6c2628f829fe70b848128feb1f9340f44444fb989be044226dc8c105a2136a475c4ab1d911e9e8208eba8e03052402080a68b4b0e043d641f19d8607c42d2859f0f4e1c0476588eb1d56274475d87890f51274602782db20e923ae83590590f4e1e1c3d447018e021e9a467c73b0b892236028905085ff1bac1b142f985f20bfc1b147a78b4a167c02887a70c0617fc3008eab1d8e3b2c016806f0fee230441c8feb032e0b6c112906d1d751e9e4468ecb00a21e9c016806f0fee230441c88eb1d56233c7f58eb305b6073475d48eb9d960144016806f0ff221bc44590251cde167c83f83da919f16942cf87f7118220e40cb821d044a3b1c36386e2911b01442cf802d00de1fe43fb886f1182222c41c83db098a223475590610dce1ea2446d06b20de1ea62ea8ec88f4f1744762473580de04a408f8125004a409c75d8e6f1c8e052415f87288e031e043c190568d231a0434287a91f7117ee0a480f285bf17ec7f942d78c761a120f8c2df1d8607c475582d70d223b04832878320a91b8e31d86a28d23014401687810f1a01bc7658ebb0fee0b6c46084db90723faa16bc02d0bfa05b4028806f1f9e1fcc3fc87f711fe21bc46088cf111620e41ed8feb032e087416b8ecb0e6a169c31a86911d8e133636385ff0d450b5e2fe816d032e087484542d5898a0b4408841f185be3b0c0f8906b20b2180c0ba8fc900a2176c01687810f0e01bc7658ec90fe61fe43fb85f90dca23fc43788c111d6222c47b8851204a0f6c73784c50e6e0b440d481b70c5a087475983ad04c609a40f786b11d8e18ec34187a10e020454152905a83e33b0c83590591d86180c0ba82df1f9201442ed864919b23354016806f0fe61fe43fb88ff10de230443d88eb111621444e882d1035206dc10e8eb311320f241e3849f084a155426d8ecb0bf20b5416b8fcf07b610642be84cd0a6622f445a88cb121e21b4446843303e207de1d6826283e307dc0f8834c89b708741688cd70f4e3b24371875709b60ea43df83ad0c76098c840c1ef0d091b8e2dd86e30d0a1a040f787a104c60c4438047a78dce42143ab8725077e0ef426d87a70a912266352889893a30144016806f0ff221bc44587f311fe21ec7e49081005a180c0ba85db210606a44e883c9210a3b242558e47023a421c73750858dce1d5c27384db20f30ea43df4fc9a0f23aec0dd8eab005a17f40b68051210a065c10e875900de3f3c3f987f90fe223fc43788fd119e222c7e48ecb2117180483085bb0dc6169c3488ec721131b1c351508580a241ca83cc75900a200b403787f90fee1fc443788c111fa222c41c90851d5617f47e48ecb0c0241e483050858eea3b048429083023a048c7378e47210f137c7bc508386064102837c6e7023a1d5c1818e6ea0d706ec75d5063901e206a82ec1eb06c53f767ee887aa0b304a47604639805a40b216fcec51d86014482c802d00de1fe43fb886f1182222c41c863905a23fac75582df1d760bcc1788ecb204a39ba16fcec320820144016806f0fee230441c863905a23fac75582df10a241bc8424feb82da17f40cc463985be1d64028802d00de1fdc460885110721fe4437888b0fe623fc3ef86391cde4094765905d1d5605b42fe906b03320f6c0cb8eb3020e087411180051fd6386a31cd0831d7618e48315083a10642163b08ecaa1071d6430084df0eae41e6373876b1d910b7e028802d00de1fe4437888b05be3aac83c90819d9617e481283db1cde41fe26281bb1d7641f609190091c8d41ee24f83c8a0f30144016806f0fee230442882df1d5641bc737905d05e6047475d5071920a23142c7505d8c0605d40d481b703760874759905d1d7541be301817503760c0c75d81a9036e0874759905d8d7622661d6826885bf)) (q (ReplayFast.packedGroup 6 0x12dc192829901ed12863d48eab03721ea48188ebb024e07c42f78cd919aa0eb4360861711ae235446c85cd006e23fc47e88f110f6220c48883c9078e0f6c1ec84a9094210642be8533116e41c43ec50558ee23b02826c86f10750b560b688311106066416a83daa09717bc30850498f52018c0f883ef0bde0f6c82884c51d96411e18181109f7300f47e041b3a00a1ea40f885ef0c2a235447e8831036639bc03080cb1f7140c60da8eb2a00b17340f84ffb83963aca7ebc05f00e9237e00480be914b07c42f788df11493f560b682250d5a3f5a7dbcfd50c253e0e1ed888911822374764c6c10c251346418888303320f6c16884d09d8f181431d85c48e6b00dc7db8f450e6922c601b88d711aa23fc47e887b11060f1c1e483db07b212a4250857d083214cc45884d48ecb1d9416f8d659faa185248ac0611f0523d68198612914b12d430947a99aca07c41fe804c8e7323d47634737920a229239ac5cd2055013639b84c5009a3b046b2873503e11cde0f887371d9617b439c804d1d82359402890511112230446e8fb68e6f1ea483b87368f531ea473748f79e660eba3d4c04d1d82047c6b24739809a40c47604737809a401476045a382da06620d9c16d0be241ba026cd6503e217bc02885a3098a0f6c44488c111ba01342e682ee809b07c42d1804d09be40e2026ce6f0eb23594028873903e217bc2d184c507b622244608839009a3acc0d98eab02da066416881171c8e0ee419d82bf2095168e6b280510f523b2c7648e6f122a3fec755810f03e217bc1688feb107621bc46f88f705de168c39b4ffb8e7206ce02681b31d6524563d489151d953b263d48ecb0e723594028804d1d663fcc0d98eaa8f531ea4824873893a305b484c822d20bd1ea639c8e6f0f0a35940f8860b022e391c20887a891eb411c0f847a78c0a1b8a39ccebb1aca01440f885ef0c1607644e884c507b6222446088dd11ea1e9c73784df00d23b2c3b2812305de391c2d190850e7127460f8860b03b23aec6b289d100d241f2761c06902ea0c0c7fd404d9aca013476184c51d9140c63b881f09d9307c420187358bde01441ed88891106230447e88dd0fe2409c39a8ec8a04f172c3b682ee871f052c1c75005a0aa3592761c1f11aca013412c860b1d86075c826811f1cde01a41788f789d8b132c1ed4ec39aca4154026c04d1d81335e0b69030916322c447d88b8922b1d7c0f848f38be241a2475c77303e11fde2e685eb0d5a184a308c6c10c2d137683888a4896b1b040f8404d9aca07c412c860b03ae077402687590f0a1e2c1988ecb1d921b042f685cb0c22235446e88fd1182220c3fb81f10bda0fcc02883db204a131473780690222032c4798e46809b09640f8860b03ba013473781d71aca104425a44d9840e0d8a25ac05103e20fcc2f782f100d205d408784c507b6220c47e87f111e6391c06584dd00a2335c25a84d91e5e23ac01290270102008a479c05103e20fcc014806e906f00b446e88c10fee01ba026cd65022e391c02681f10c1610443d4802d03e217bc1f9883691d707c42f783f30f5220de26288039f9a0f6a3d4c1f107e6147c24f87a9096e3b243b3802d07923d1417747d78ff2401430942a59076169c43788d283e33b0c4018d6503e2074475d41f1900635940f887d71d8107c615288031aca018c75580611cde0b642fe81f10eb2012476187810f0e3b2c76484d30dca1ce447988e7106e424a0f8cec3100635940e882a5100635940318eab0bfa017c70d80611cde01247618ebb212620ec437888b03e217fc3008ec71d96115c26983dc8faf0a9403081211cdd07c63eb81f11d65218e1d5815e8faf200c6b281cf1d8507c675d82a50092200c6b280611cde018c7559093107621bc48a8ec303e217742ed8ec91d8a1dac1d686bb0f461f5a0f8c2a51006359402480631d56017c70d82230bfa07c41ef8ec30c661a9426dc3ad11d50a960f88ec309b60a943c690a2854b41cc75d84db1d86200c6b282a5039e3aca152cec30f0e3b243c08ecb0eb207c41ef82a520da3aaa152c3ad00ba0b6c16f883111fa218c19282a5212142962ea84ab0e0541b60de8ec289b741b426d50a39d820fc40e88d64900323f4400506d9d860744836465b83f61744218865aa0db41b40f84fd39fa60992841c3df00e941ce0f883e31d8123ae0b6908291331624425c3ab02cd136e76184db1006073c6b2480387ce07c226dd0731d5617f402e816d1d7607c41ef8ec31d66428c6b284db215216bc2d885a90b56176c76290a71c36088c0cb8833106220d447f88fd11e221ec4258803113242944758e47019600f401180770172115c7b18ec70d460e9c0f4824c91d7171c47580370795429621890a4a15341cc8518d651d563aec75985fd00ba05b40f883df1d86429c70d8223032e20c441a88fd11e2212c40188990c6617fc7638457017201e48524fb980ba3ee2853d073214635940f883df00ea002405e50a5a0ea371226dce6f1d7641cc8518d6503e20f7c26d50a380da074a839cec303e206f4836c3e71ac9219e4878867069927467378ebb0f4f04746b241f183e23b0c3d381d11d8607c44e88eab0bfa35943d390a320da019470d804920e641a60b69068a1473594737802d13a23aac02490a180de17f43fc87f710de23044458839213f0f6c0828feaa0b3) (ReplayFast.packedGroup 6 0x87c224844b1ef204446fd80c719b200dc75d87e10952123403d886c9da7391475386c3089e015c268c5ef1f2106667d783df015e072c0cc84d11c3e3abc75f888d889e3e2a268c19903963ebc1ef888d1c2a386402c84d0911b06647d780af110a17bc0e58ea90ee6173402983df0c2a23547e3888c910b0f7c44244d185b23f520ccc1cb1f5e0f7c2688e071c2a387c70c87350b9a42740cc4e6b824e37ea268cfaf07be02bc2688e731cd622162f8901f114913460e58faf00e20f7c05784d1081a409c7578ebf089e015c45288eb1b8a221476882d105b63d4c0888ed50196392401b901109563b4c3be831b15e9409e057844f00ae17bc1ec901f9f8e235435f8e429c8b22947e38e44a0230f141e484250856171c767820b0d960b5a7f5c56308793f562e681998ee60662722c8d51fa913460e58faf07be02bc8088e4509a23fac6e04e459c8a3aa2808ceaf1c8b113c72248a18d7e163423988a10c2d40167a98cd9806633627fdc5d507913ebe7fd8f351f5e3fb47034ffb9f5e02bc7f9c44f15a1274622789d09fdb2b540818a4e9fd7113c4528dc51f8e235418d8fd58d7e185a7e8c5cd11e13f2656a810515553ec61168b389f5f0f840574905844624127d5c88907bb040c1ee4fa18d863e461ec90330c2d2746735805513a239b27c5c2d91b893e0e29e859c9efb410c1ed4c13894e2b4a268c5ef089e015c01984d119b118662658c128c2f18642cf86169ef716142ce4085884202127b6c42d078d3d9e1e3859f07b13cd60308fc100160432765c00510f13b067a28e429d77390c2e680371ed93ace2f888f301863aae46a8e429cdf17bc1ec48f380aa23ca723c5f1032d391684e8dc49143228446e4e438b9a184a70dc5ef0d860f647e884729b8b213c7e4887a9acb0eb41924cd9885a3ef266ac7990dce1e5a4e8c5fd044623fe47f884e922b189c3c087870de61712489c7351c8a37ec7218911914a17f411188fe921f113c2268e20920b02e480f819691ff222c826819691fb017483046918bc21a42273c60509cd23ee1d38fae91e317c47ea46118be21842475c5f513a123a60328f6691cf01a476548d387de409a353c04b11e5196e353865a91a3013c83448cb8f164192464c05d1fe5230602e9092917f05ac7c548bb9f423e7a0a1c1350285054e09b815282b304dc0ac47a58f361e920c1c16b030505f60b5817c830305ac0c04145826a05120a3c135028d050609a814090ef0c4479a415b826e056a0abc13702ad055609b8154832f05b40cb419582da065233ec26d0cf9208e43b8822902f21dc40b48a991962322437c8cb11511f9643787e48ff321bc3fc47e391821f8a444c8c111112016460880480f723a403d489391d2224a42bc8fb10ad21a648288688fb724143ed488f920a223a435c90f10d5216e487885a9173239c489489f91e2227a3fec8ff0ff9001647e80048b4f234c2d348b791a2169a299c8bf0a6522d645c853290db22ec299486b916a14ca434c8b70a650d36436834c8ff721ac1a647db90d20d3203dc7fb00f500163ed80048fc71f8c00247e58fca001245ec5bb0d0522962fe805d111b113c1ec488380ae426243dc05d1fd521961f8888c82ff174c0bf484f80ba3fb241dc585202120c61de8f908f5316047d5476582e63df206bc13b01ad07b60bb81ec88470ef42114151827205420c8c17303210a5e0bc8296893b0efc24e4739874e3ec239ac05700ba385210ac35d06b20c1a057c0af00ba3aac02b8e1b0f5208540308f6703360302349c3f90e6912862d0869284370bd480a41998be205b46b28198842b39bc02d80ae83e308541a9821a836714cc1a684a1117906a600c80a4815f07c41f280af03e241540d98ebb0eca02bc0f881a92071137e31d8680835340140d98ebb035202bc0f885ef0f5206e426f82f51d563f5439c47659d66072c3d444d1a0860f620d4c1a9015e23ac75987650f5106a60f883e51cde07c40d48eab0b9a07c42f788a510de20ec7f581051f0506a60d981a91d7506ce47580af8f5206cc76084d1015e391c093876583963aea057c1f10b9a02ba180c301021502be3b28e6f01961ea403081f103663b041f780af05ab17bc16a8f7b05dd13460f881b31d820fbc2f78eb3106206cc76080af03e21d9473783ef02da17bc268483191fa2354308476583e206cc76083ef015e12d62e684b4836707c41f287a903663fec3d487651cde4014057816d03e217bc17788d511fa20c4441819707b6088c26289151c351d9680280af03e212d60b685ef05de235447e8831110641140cc41b383e20f940f880af1d76401427585ef19b233540d9876505de391c08c88b0815f07c41f280ae8943232c43640af9d56128405781a983721ea2057c7a91c8e3aec0578ec1024239bc06590491112230446e9031209607c2057cebb0f5206a48188e47200a07c42f782ef11ae235446c88ff11fa23c443d8883109e24441ed84c5096a02bc2c483ad0fb102be80287a9007a147424f907b00660f0c6e28425029202bc0b481ef075609aa0d4c7a92062401475d87a900c605d40f882ef11b223c442788650c1212d41d68269043a1d140d44ecb8196411a432c1f10bde391c8028ebb05de235447e888307b6131446d88e710ca1ea401e80630c163b2c8128e6f019604441688791075a))) (q (q (ReplayFast.packedGroup 6 0x128e2f8804f1c8e168c1428399046a211c3fd41b38bfa00ac0278fcf00de1fcc3f88f531ee6030c7e383c707923f0c0c0887b032e0f6c20c848d09460dbc142839903c215f40d94faf8b0a1ef2436c4ab1ff510767a9804f02da00b42e687e107920f1c20e855508b21fac436483d8b761caa353c59b02c108ae2e7802b0be2012c3f987f11ee6030c45f81810d4e391c2d1828506de08a41158867107a08027d0c5b5212d05f6150817c9f230f9c0374f8b8dd60a5a7b6c06f061a23747b3c6c11c853d6e2e78ce0906302044184f458bde0fcc01585cf0fad3b5632181ec9da716ec2d5872a9da3009c025806e9d9f388c7234ec5804e01ba355c0270bd61aac3ebc7d700dd244e21283c68e5301040a490530e52127c14c891307913b0615d80f09d7f173475b48f58bd61aac22688f49d7b019405e4ebb8b36120203ec07d00ce02f275bc3c9078e3abe2aa848d1ce710cc449886c9c8b0a8c7224e6d884a39ae2ec83c69c93030c71181969c3b17dc0138e1c9c8b175c0c04e258bb23db2711c21d018138862fa8027089a3f3a70fc41f0c8d23fe10e88fe9c3b08b470dc06f1c333f8c0cb4e1582022aba46fc8df00e937ee36183eb0c2535961f0805891eb23d41ec4ce1806207cc7e14cdd806e0a840c048b5914e22d2220c44111ad335e1328fdb0c2d32367b988d70c2532262278e1a97c700e42ec902b0542244e44087e70301243e02e88d98bfa335a44fc3f9088d213e0a4816090870e241094767849202ea23ac4cb07d20f6a239c03f00e9111e2ec8fc31e960f22220cf730301109e00c80f687ab110429c844680ef17f402e816d01863f1c135887b07b601dc0838004878717f402e8225089a23fa1b2c0370ecd09ae2fe805d0186419c0cb4239960e2c342768afe816f181c7b2405b9d823362029c05b1d89000e38285c48003000c0298faf015e0004703805b07be06f40dc81b500e6387c70c8e170bde04843618e1d1c86235c46a88d91ea63f1c44f85cd19b240941ec8d9f1c4a1dcc1e181191bf6052407a80f3051a006482d80a5084a0e0c23a82c70b121df428e400180063224646805300c6064c7d783df015e06f40dc81b500e6387c70c8e170bde1b0c72188d711aa236446d8f531f8e3f6444f8f77016e38742e68cd91b3e0d94346877300020f0c8298dfb006e3aec7de842501ce08e410e819b04ca04440f78019015108e63038f6505a23592000c6c30bde0f541ec847308e200042bb854f0856109c246886b10da20f442383ad04d209ac0f08203067a08e21b2c0af121e388205bce191c3e13ac3bb80b71c4a13243cb8b06816f38644738e6a8007014c0de80530372015c057844f00a63ebc1ef8e45109e2f8c66f8ebf016e388c75a8dc9000610ac767831b06460c845578ac11536066c1cf828b06f60d8c103c2070c7e244a001c0af07be113c02b8eb51b9211c4757889b006e3f1c72483d7029205842898002816f02bc7228faf07be014c031884f17c6388c05783df089e015c75b8eb51b923afc6708cdd09d638545778af50a32145c5788aed0a9a15dc24680030856109c2998869102e210c45783ad158202dc44383d90bf2135408c8e490282052451c40b79fb239b4135821d0442080c7b28365073e0eea001c44f00ae3ad46e484711d5e226c00180371002392405b9053020639ca75ac033085a3abe238889d11363d4c7e38f669c4702bc7228faf07be2f8c3628eb697c7015c22785ef07b23f1c46a8dc51c861b0c71148a180ae220c113908a909f213c75f8ecd015e113c02981211ce62bbc26481271daa239c724484f9f5e391442780af089e3ebc1ef87711141213e02b80af089e0f7c4278be29d5b0a2c16243c387be127c28985170786117c5864eab89e62c1a754c29309253a9e0f585c49cdb212c1344e45836a014a711ceb70ee63ac2710c6df15e52f8e75a8be31d993856057844f033e181c7688227150937162f785cd20692f8e2f78fa096cf16cc34049d18c86244e03f81ec92233d1430748b18e3612e2446c44f15dd22162e88079006607ec04a8f5b078d213e76687731d791d9e25383c489a30e9c1b144b5827e12a62c4816088932d9c0808be2833315943d540c7857e12e2029cfaf07be01c402986310816073c0e880c703323aa43ba8eac8333066470c87751c39066605780550332244475a4199815e01643ba8eb0818f02bc0638e15089e2bd2063c0af018e386470e81990242381a0ccce1d024e40246fd40c780b23ad4758844f111a371473682d10222032c093891280a73ebc1ef80af0332014c70f8eaf00b23ada03dc5610975016602a891080a706647d783df015e01ec063875900a6385470b80590be21b0c4648e250b9a390c47888d51c42030c7e3860511fa1b9c3b38e2280a702bc7d7819900f60f7c02984a91d4e1b0c227844889533ebc44280ae818f0f7c0638e1500b212d2063c0531c8a3a9c361844f09a101ee0cc8faf00e20f7c057807b018e32346448e071c2a385c2f886c30e6a1dc42e68e4311aa030c7e3887b07b60b443998f79116237ea063c0af1f5e06641ef89d1018e3a9c361844b889e015c224c5ef07b23f1c75540c7815e113c84e83df1b8901ee03883df1da632346448e071c2a385c0b685f10d861cd430b88d711aa3d4c0618fc710f6065c42783db05a2) (ReplayFast.packedGroup 6 0x25ac65482bd21e62dea4b5cca90a76151468184c121dd060e29d8547088a227c6378cff08621744214802506aa0d8410b818318a6334421885d102fe20b443f83e7078d060e66881391632009401e8ca901c604e40c1882d10fe2e4c1e5489f885200941aa8361042e151c29d896b18f6111460c8c5d007e00f47b68ce319622e1c8768d170812101c6918d1f094e227a876c42d14d52e1e8768b8714d20f8c87bcb7d1a3d2e1e68b83e1089e2e1a876cf431935419e5be8d1698333d0c4b58429004a31ec60c8d2307fa173464d8ed1061a23742f78ec898330f9c60c8ce31f221fc406190f721da04f42fe88d120cd43de02790ed836233c27c8c05100dd3066808882d061a01447c84b9381ca2c625c8c6cd0905025603c809492d710a487490ed06aa0d8410b896b0a8e14ec2188445085243a4876835506c2085c4b581fb14d52df609c86a692d700942a383550a760d7c623803f007a11147b68c6b21ee31dc5be8c1912d62e443c381d1172631c4162832116f52e46633853b0a8a31d425d84a7172130662ff8c670a76151420486cd21f231d425d86bb07c6129c60c4b7d98ce31ac1aa853b06be151463f82cd09822df287cc5dd0f0e18ca87bc5d10d7222fc7b988d707ca17bc30950eda1da10a47a18c6507ce00943eb8c7700a201bc3f987f11ee6030c87b81b118da17f483450f798d6174c7b68fc318d543b61aa8361042e43b287acf4319311f5e02886b90b920fcc2f787d6a1db151c29d844503f643b2879c13901c62c62878c3c71fbb3f7403750ef89562e423b3c13d0ecd2216218888496fb12ac1538b7ca1db10c453542f185e2406a875c0c51ee910a621490e98a823f8e1ad87be9edb3db48758c7a9edb07cc0fd8ce2935f26bc113822319e526be2a385410a76151464782251ee9264609e80c4930b0314648442986aa0d8410b85470a7610a467f8c6f1322111466881fd086226124c8cc6f19fe151c09d853b027a05cc0118445086224f24b4c3e507ce33f40e48c52885310a41aa8361042e3db409d813d12d207d40fd8c6b02e626440114993889e43a24c8c1fb0a76151c2228c6d06c20d6c7a1824d18ca2644111865513492646636836106aa0d6c29d824d18ca088c3d889ae931b3f8c037496986aa0d8410b8f6d085214ec2a384451e8625a24c2c13b027a26344c7802292d710ac2188c7292d30d8409d835b027a09344c2896b004626444b490ed131925ae4c9898f12d643b605a843118c9261e351895f9e860932214c13b027a31ec214802302e6338c0f9835506c2085c48f442986aa0d8410b8f6d19e231ec346813d006617f402e842919c607cc2ec8fc312be2092214ccf100ba17f4019813d0852348c0e48c5d07ce01bc3f8895f818641a4833442999e201742fe803318820d84099813906b60f942e690ed10fe22241e483c719b20f641ed8555085212342be8869112e11640588223049a257c0478986a1db01742fe813d107223cc833c19720ce326a7b6c13b027a05d401190ed18f600cc8778ce3035e06c462e8d2307fa01442f78f6ca1df07cc49050eda1da07d449050eda1da07ec49050ed827604e463585d1035a06bc0d88c71188e31dc01683fd0d7217bc30988d71ea60f2424f812301e6319a4c2c13b027a261c4c28022a1d707d463550e99e8631920aac10302a93ed62b583871f69439e04781448cc7198c33785c4a1ab117c2a7808f028a40c486a50e58bc212e2871c38d0ae643243d8870521a5438642f8874a1bf19042a450dd82ee05d412650db8aa6414a86cc2c32185435e1de843ca1ab153c84550d38cda19842e250d18e1a1c7c2e245b58b6a16a439550cf813e05426c4c3e71b11433636482d6a19715b438990c8920f155c37f87a5120e431a864c38d0f5d431e24684f10959424e41885489213156c4849092a12315cc848420186d2096c10050c58b761cb2861c5e5032143063168796a17f0ea485ec74304ab161c3de425184aa0d64128420183c2080285dc48d10d542e634e9078a16f177c0c850b58b0a41e2859c5650f6142c637f82aca15f126406b50ad87021ec2855c25d03c219440478200a153161c7cd5039873a1a3c2c08419016a40e2821c37520861bfc40b890d212520f63d787b10bc220f434250a78dda1272851c39b02020ba27edc6ef1fb5212638a82c6846b212411a509d8e8a1ef242ec7db10ba0b8a424c821109142662f285e30f65425e0f0825d0401424e32a855b0f4942461c687b0a117106421950858e2a1eba83ec5e105ad41ee3a787530ccb19c433285c4a0db15941c58585074e1ec43de87bf0cd241b2837c38b20dd41de0c282c4a0e7122c25c507190be2072837c56520b541b63028f949157205c455415b8b0202d40ad5065830a0b1a830c49109c5417e20c8458a0b719d43d850559ed2116281cd03908b1414e0718142a0930d74109504786b2084a257c4af0a910a7608282e484070a74101504590ae0ab2821c36f0aaa023c0748146a0733da40ad5035886640c64498812a04f108c2a449099212224c219501f83360932808c5d919c1053e02080f90272053c2a450098bfa065a7fdc82719c13f6e06682969dab3b541b14fd5a13a21ea3fdc10510f5128e2e7802b0fe61fc47b980c3117e0604723836f03c2128a2d1c02b104e3d6a121c2430181)) (q (ReplayFast.packedGroup 6 0x17a4303805119de01bc3f88f4320810d9631d86c9130e0d94025876719310d962f190cd084a18ec364854106b601bc3f987f11ea63f1c1e3859f0baa349c8258caf06ca347430a84c50d461ef40cd86e720161d5a825c04521b1410606188d11931336686887ae9347060c07c804706c20d5410889a319b231dc0f7863b0d92178c4e2836106b627e4302902d20823d0c12681ad075a342a432c0511f9a2192820c051004e01bc81687f5043a3f64131502d8d921b8a805c3550a761df469387af0baa1a0421290f099b3060c1aa8361042206c4364863b163317fc4c3c36106b6261a4d1c04701f2060c31d86c906aa0d8410885e3138a04f409d817318b6268c7b58b1918b20d541ad81c70c6231541dd8b938eea0eb44f249a382e60d8409d835b027a06c40c38c511e86008c624824d0446268a58cc5ff02e618ec1ad835f0a8a2e4c20287810f1a06c46318c55060e245458c8c50938b05cc1aa835b06be15141ef83e718b60f8c2ff8633036231640e38781122a314462a83070776318c16d83ad138903e61f280f8981f023c5304803884a420207cc0f9008e336460781830c9200b480585ef00a2200a805c02d08b601442f78c3d02663f3c037857d0fe63d0c7a98c6508a63afa66cc04701f2402c63986c319b1402e02380f9181f1b046075005a00a1fca607c0270bde303a7c8c08900093d162dd868899b317bc028802d13b1335e0288f44981f01444ecc06f061a237472140f993b203e462c860b16fa317c62385470a76315c21f8411085a113460748f180ba23c2450c07908ae22824ecc1830c76311c01985cd01f23164023836106aa14ec36089d918ae1b242f78e4311ae3d4c7b983c9078e3d6c24f8425189e178c34286810f5e27e43be86e71e621caa4fcc54106b61ef24ecc6c119b23d4c46b85ef1c8503e6023877101f1185602883da81f303e418688dd209503e607c802d1f2117b609d8139008a03ca07cc9d9188e315407c85e90bda17c46318c5105e63d940d6821d189e07cc3608cd681f300cc2e6813b0272185434988d718963d4c7b983c9205a404424f8c61189e0afc02280f893b3173409d81390bde185434988d71ea63dcc0948c47189600cc80883c9205a313c24f8c61008a0b0c07c49698c763f92023c04706aa04e41ad87838776057a023c04702761e0c086810b05ea1514275854109c11e0e0238cb90f0613ac4b480c7827604e429d854501e6031c0784783808e32e43c1803d12d3046c65447838f0632e23b1c5ed0ec618523c1c11f18a5011e0238b7d19f518d609d813901e5045609d813d0b82402a023ccf9008e33f463786bf19b23d4c46b85ef07ea390a023cc6f0306151c09d853b027a011c08a80230f0633e421f842d07c227b44b48cfb0816314c02889d90d8e18d468049d999f631bc21685bd0bb60d841aa835b0a761a1434089fb04221ebc3c389fd038e1f441dd89d892d313ac67c85410a7616742c689f88f0731bc09e813b008e045401180330b7a17044c281830bb60d841aa86d312d233ec1f190410422334434285d9084a0f1c43c80c31f8e43bc62988650252341467b8783037623f467350ef827604f42048f2ca08333ec0e381c919ee04a462949698da616f42ed836106aa0d6c29d835f080a2e4c87c87810f1a1ebc6828cf70d0608440d8896919ce0c1c58cc2db138d045602389850306176c1b083550a7605cc2df8211022a33ec58c86d3080a1a0c70ed0f90f5d2c661aa836102e608442df8b1903050456637817319a200c41aa8361042216fc02389850306176c70e862f0d0a10941ef817319a2176408a8879078d38760ba8ce702e633441aa8361042216fc2ed813b02720d6c29d835f1c3a1b4c34186330f5e1e243bd87130e2a33dc1838d0501f20b6c65482a1136138760b9835506c208442df8b198bb62c647e28684970f1c4c3d74b198a820d6c36387be822b05d4673805d0bfa04ec0618fc700a60f6c65c84c5022a0b4443d4985827604f482046af87f61fcc3f88f531f8e18e44328d030ef6341231ac44d0d5e3ad22d3c5b30d11011e01281830bb60d841aa804719f643a4363863b0b4e314c01f803d0422334465486850bb2129c21283cb11021f9c0e88cdd19ed169e0238cfb024a169c65445f380a20fec3f987f11ea63f1c31c90511a061b9c68245a799f604ec2a085450252047c67b8cb9021a3d8c17a84e0808f31bc1b0835b008e17fc3018d0119ce093c2d38c53007e00f45be8b868b4f017409e83e71c3a2612023c025001a003c0c18c6f06c20d541af8545008e00f40228c53042233440b585d91632340460c90ef19f21b4c5c990f90f021e3448a8d031a0a33dc31a86e50be639143f385a6a1df0fdc7104c1987be10147108cf89633176c2a3853b0d8e18ec58c8685080a10fa023c1830bb643a4363863b163210142058fc5008e061c3424b938bb61b4c2028632970f33e47e2842d19a232a41aa835f03a233dc16282a115312c66006800f0bb60d7c2a2896b8d8e18ec48a8632913f1ebc3434429827604320c1c89f18de33fc21485d10862060c0fe8cd1007e314c01283e7078e21e40618045195200fc6298117024632e467b901b035a0b4443d8ce6830714ec2a38445113e31bc67f843108520d541b08217030600fc0228c53195225ac0918cf692d7) (ReplayFast.packedGroup 6 0x4e40b0859b111b315c308c44f1509086e27580470a82151410d8c5100d2313427184cb0c22223462b4611808e086c6288069189a132c27585410a8a138c6238c5306c20d54308821d044e317c482821718ba07ec59a80b517292416303902c8c23086c6288611033a011a41ec457175d18460238069189a132c27585410a8a138c544421b8162011c0c9806b06b60d841268c530bfa311c03c804920d2241441c80c3089e115c44488d518ae317c1f183db20a213146318605107a316c4698c61043631543b98610907b181441e489f8e86138241ec6cd01f31b8c4428c5c818f31a409c811f0d4e31d2062c13b027200a40158ec118cd011e07c80c5008e101c0c180730a8e0d841aa813906b614ec2a2815f02c211f47ae83bb038a031c19c8333042212ec41e4047818a0d541b080470422061c03a4047818a11cc4c88033008e031407c889f132626942ec8425202220b443f83cb03e620a43ff809516fa3d0c27e8c96934b2df41f18cda932704ec2a2813d16fa3cb4534803d03e63d7c6528c1319b5264606280f916fa227c09d81390a8a04f44c889931e5a28d401e8c671ebe03945694991932231944d289b79e462a024d2cb7d07c631d24c9c0c506c20d6c7a1824d037a269244fc0f903060d541b080c5132600fc108889f219a011c09c835b16fa057c1dd81d10372093c4c889af12be2a0241ec83d0d0d227e0c180f90a820d6c44f86c90f7d26961f28c76913f060c2f0835506c203144c9803f042214ec44f495f87ca257a4d1c4571351264e03a80c492bf0f8c68e4907889e250207cc0c501f20d5409c835b03721e0a472cc7303e602ba44ec0e7120d1cd664c822319dd13366678223191508e631d84cc81f303e4023836106b63d0c126823918da31942278fe084730d847a1854706aa08e410880f9008e14ec1f0843f0e6a07cc8764735999e1cd464585fd089e01e4111908c9137113c64546b3959e28d40478a6888e30d841ad8d30847303e406280470306151c1b0813b06b614ec09e8173007e10fc4c280231e86093411c8471135e1b8c35286c70d6633bc64783eb089e015c75a46b38bfa088c1f0805b193111c621689a4847331b4632844f044626a207ccf4319d631cc062804706c204ec1aa835b027a093464a8223124a248c011803f042202bc0f98a60818b011c1b0835b027a08e423886b31a3203e41278ceb018a089464a8457150903e611c847118ae0144016804718e603e405783e7134503e6023823901f206c44f546b3830618ec02380f9047227ac36385ff0d460d841ad895f0306011c07c823913d60d841aa8fc503620842250c5fd1f9d11c6250802d08e21acc21689928d67128435983ed008e08e42388425030603e44f585db06aa14ec7e785e90bea17f42fc8c7d18da320431d86c702ea1a044a08f948d6710b423844a188e210b462344718306011c07c823913d6151c29d89b7188e3884627843f08e2426c3638173027604f436289fb1ed511c61f08033027a317c359844d0bea22842388c49113a226c0628f5311ca087425083c69c4326dc1aa836102f60844623804703e6388462f844d14d938861aa836102f60844023818301f208e47e289ea86cb0d5429d863306ca074a4fec5db13f926de1fb89b693fb18ec36385ff130e1a0a4dbc9b700a200b403787f31ea60f1c2cf89931f9d26de02380271e96011c11c80f913d6060c1b08355136e084471090f2936f009c0288fcd00a2151c11c853b087e3b14013804701f227ac0c190f100de38843f987f50ffa3f6404a81b102e604ec09e90eb0c761b1c2ff909b0d46061c0c2821d004626dc13189ed063e18c44fe50eb8a8e0d842a0835b0a76151409e824f21d511c6359844d08e143c60d881c719d222947a18c929d8b3b143f980470472060c07c90f113d543ce6728fc59f8a426a878ce211ea607bc01385470a8214ec2a2843f21360f1c2cf8fcf089e3d0c7ba4ec580a23b12594cce5038e343a4f5c547027604e429d813d18ee316c68a802707da014421690f103e6337c0b9843f08222ca44f589ed0112008c0228caf01be0f163f9806e81bf3d4c3f080df078943c663b8c5b1a2a10b402883ed004e01bc3f987fd012a43d27a5c3f71e9543be38286f2a1b30d541ad83bb0a7615042ce813902c5420638287ae9e9740447a58e24a01704ec09c80451d810bc61788cc49c3b31b467988a1191d34c6127899098ff31d431c905118fe1dec6404c6b98d6327c533825d1591327e12d825f14e931ae5308a8d04c229fa58ccd311106327a4ebc5f51f9d27166388cd300a2268e2ec8ffa847308e4874476798aa0d541ad83bb0d620eb45ce43658f121eba11cc047030618ec36489a306ca176c8668425163206c411c8c47189e07cc808803110521ffc04a8767189108e60c1863b0d922c640d8802b07ce08e24c3c3550a763872015c02b004e31aa11cc051030618ec36485db219a2c640d884250a8e06ec4c384051eba18c403787f30fe23d4c7e383c7078a167c2ec849f0c2a336c26284ef0471261e0c1863b0d92176c3418b1902ea17fc02383550a7618cc3d7868306aa0d6c38283bb0b8a262c4eb826113e90d960c189a301f2011c63b8c5b004e0d9466f90110bb220b418683e71ff63b440278c990ece33ba1b2cc5b0d9218ec2f189c506ca)))) (q (q (q (ReplayFast.packedGroup 6 0x636059804b0066063462e802d005e345c67f8cf118ba43dc02485fd023e331c0328c9b131a23420c6ccf1016633fc0258033005e345c1b0854106b6151402f806116fa326c1268cc71a3e138c11184cb174902ce0258033005e345c2a08545016631740308b7d198e347c27180df89962b52059c4431a3e02cc06ec1291a1902ce09c902880970f8c3534033805e345c0598d2300660fe487b403381be31ec0598d230ffa3d0c64d80790b9a00cc29d8547088a0d841aa8139100a31743598a3512660864022818d19622a5c07480dd0792012c76548058ffa14ec2a380df088a31ec0178d1706c20d5409c854516fa00f401f8d1f097632c410c84a7165630440478b888ffb02cc69183e5027604f479646a79a3e110e0179066841328bc531808f1531037e0598d230b9a04e409e80df07ca110c21286a7014a07bc1048ce30d7300e4355ce6b11021f9c7e146a7805e345c09c803b0082317465881250d4e347a221c02f1a2e04e409e80a70076010462e8cb1024a3aec68f40df8166348c1f28183084a02cc69180df20ea317206fc5cd005a037c1e3418386c20d5409c813d014e02ac021821281bf00b40288fdc816700bc68b813b027204f4355844318ba01440c183e7005a3d0c64d84571a561b342418425126601bc7968a35149e1fcc02080b301be32c20c1c44318ba014463d8183036e33c42fe8f4319361ae479187fc8ff300b409c80ab084a0f9c73546b987ce110c62e46ab888631741f38ad088870d841aa8139027a07240e78047042600ec052423f8076029a017c45b0a76151c21e8443193608fc671802f18f610047fc81ef007631741fb804b0947176401c88271f85110e7a1806719e2110c67f82430bfa01747a1805f18ba0fb4695844d11fe0302221c23f005e31ec22d836106aa096410984018a8e04e429d843d015508fe0178c7b0086116c29d8547087a3fe2017c0870886326c200802f047e33c2200c6b907ee3172017c4010d7231742218c9b010e128c691802f0386060a017c065038e00ba251c6b918ba009c027900500dd100635c8c5d004e110c620813319c61fe469184010b9e2014678804f0d5601bc2d184a2900b110c64d8087047f04f40338183047e02ea3fccce30d72317401383f71e96389467f8881036e1fe4678804f00dd1ae622186b91935110e227845b0a8e14ec0438443085a2b7a3ffc11f198d1ff670c8ed08fc3172430946b980be3d0a31ac06709b7093c060447f99f2346446c8cea87bb113467c426787e633f210dc3eb193107de227817c82ff3c64520417d8a8e150429d8545192a11347ba40f989ea040c660409587d63222049c78b0f5d00c609c8160805f331c08e8d0c800b011c0028c4900ce31440328c4d005e024c0e38c5505b2311c629803118ba07ec1aa8361042e0d7c1ad830514c9024e02380051892019c018804918ba311c62885fd189e05fc72488248063314c01880930d62317a049c63b005e17fc01886a50bb6011c0028c4900ca31340338c51002a005c1b083550a76024c0e382110d060d941ef88c91f2a318a049c63b0bfe176c0338c532112074c04981ef00ca31340338c5118aa230441a8fd9043a07da049c017002a18ec00383550a761a0c66c8190806300bc02380051892019c62885fd00ca31346238c53009215041ad835f0a8a024c0f98c4f038e315418282d9012a1b1c0188c5909c6132c5f3409598a2314c62f822509b5024e0178047000a31240328c4d00ce314462980490a8215140498c5f0d8e00c462c84e309962c12018c02f008e02441ef84050061024e1128fd311b102462ed8015002e0d7c2a285ff12d500c662b802f008e0014624806718a2311c62985470a760f0c62f86c7087e10b4573402f808e00146248c471c4631240338c5318b6076c624806718a201242fe8197106a3f640178c5d10663dcc7ad8c4f0bc6001c09c803103de41ac0c840319892019c62880490bfa065c41a8fd90d820992017c1fb0d720992002c047012201a462681a101260244629802f044e317c303821d043631646238079000a06c462d809507ca03e2002c607008e01a46268c4718a60124003854706c20d5429d835f0422313c0f98031000a312c0be8c5503ba1b3420290f913fa31841638c5d088a0a8c2188b7a82fb04ec09c81bb01e6316c24f83e5088d001601881f302d6032400288251eb605f462d81bb18a900be10d8c5916fa00ba04ac6c90d9a317462d83e5110900be0238091005e069c0348c4d0127315c2278e1514a500be446821b18b2166c023809100d231346238079009204e40b183ab005e02e480e88870126317c2fa83dd1671024e0238049188e01e405c880510a20244629860704ce1b8c6298c4706c20d5410b8c5d03f62dda017c21b18b2166c09c81630756011c0488069189a311c03c8c5300920d841aa845718be181c0498c4b012a1b24133821718ba21340fd8983005d02566238c5306c20d54371821718ba07ec598810102322dd41968c548127166c0038635096e127c63080330baa024c43e87ff1fb2099c3718c5d03f610c404a42678d4a1b2413381fb18b9024e1e483cb07be0f942128c5b0d9a11fa048c21b18b202c4629836106b631441268223132100be3fe802f0fc2036c048809303de07ec0f9842518ba313c2f190cc9323) (ReplayFast.packedGroup 6 0x83c45f8cd081931f9c45f402b804e00ac0168087026601442f78fcf00de1fcc3f8830d1ea63f1c46e83db0fee310c063c57d0bde17346fd83c708323ada015c02b009600b4133404b80ce3d0a015c36106b6093c015804f0096340447580c1192103160038f42809700ac027836106b6093c01380870266012c62180c5000e0094021806f19ca08ac87540c5805e1a4c02585470a8214ec2a28d1900b203047ba404b809e3f42015c02700da00bc09c813d19ce33cc02886ad19ae333c2f1820f0086076c0c880ad057a10ec67a8ceb0b9623d2013d0e907ce011c024802b00ce0194017863b018a032402580c70bde02c4013806f1f9e1fcc3f8830d01863f1c46e81071d9e32da083c5ef07b615f422d802f0c761a340999025099e09a4723887b043a041c0198c45083909a67b38ce6809731dc6778cc5004e17f4464806f1a521fc4025803281930314017863b008e00ac032806707da03241348cef198a23240198d2884d300ac06283ed019200bc31d86e30066011c015806500ce012441385e9004e01bc3f88fc704ca1b0c6758cbd1192346a132ccb9204a3412064c04700ca019c10e80470092032463b8cef004e17f470d40c9808e01240368139107a09a47238ce718da32dc2d186c3004e333c4a78a3f00de076c3f887f520163f64653826501923e42134c047009204e441a88391fb20c34037802718de057c36183ab04d120f66398ceb004e263472343ed87da0fcc68a40c5805e18ec023802b00ca019c024883d018a011c0158067002a005c036802f0b8a178c0eb483d8d4a18142f4c827004e17a41f38cef198a232469445e98bd20fcc4ec482798ee31a46368c8107e62322062c047005601940038827004e31a408e80c518e1209e02380490056019c032882707ce33bc8508cc4904f1a94023806500ce01242a0835b07e617bc03787f1061a030c7e388dd07b6184c3de85cb0dce33d46658105202d1ff61aa853b01733e544fc40b39e460674540402b8056011c024800701720fcc05980690ffa009c037830d11ba17bc2e68e4305de1dcc0d686c119ed1ff62f783f3026630f463287fd0fe61fc47a98fc707b20f6c2298455089e00b475f47fd98d21ff408e8c70816700b4036804700d617bc1f9804900de1fc40618fc707b613140598fd5191d02ce1f985ef008e012403787f11f8e0f6c26280c306b60d84126806d00d602cc7ea8ce6816717bc1f98fcf089e00bc2a0835b11e63874675863b0d9202ca400c5cd078d02e6023804919fa31dc64c802707ce01bc3f880c3017233140348cef0bfa234205cc02f19fa326463b804707ce2284692863b0092009c03787f11f8e00ac2f1801700da03f4812806b1a52181c7f286e71a4e02e410e86e30d9234540d6844f0e76342c3b58af4817300bc1f388a11a4a181c31d8049004e01bc3f8880100f202e42278d150d9220160ce86a2834b3e54340402b808e0d841ad802b033a0932015c04700da075c0d2804900560f9c03787f11f8e20142f78fcf104e17ac66b82670b461ab463e482780da00bc31d86a30d4a1b2466b889b00992016023804900560f9c03787f31ee633f466f901118ed17ae645888319c9099e1338c9119fa34042f587ff88ae3f3a2fbc5f711b2065c1168c908ffb01bc76880c48ff3387467347778d961dda3b1c139027a1d8a3bbc60704821b8a3b1c20b01491a9e08d8d068d2710ec7fc45ed8a820d841ad82570a8a138c6608c85196e332466684c9045a20f2221c3550a761a1c34285e10f5d06ce09d813d0b7a16fc01140dd8a8203f42a284e906b60d841268cf91922339c6808d05089e08b42698bae81671ef4019c6050d4500be019802f1a2e037462e84091a4617bc2038d1f0166338c2ec83df027606cc43c8f531f8e235c029876305de331c697877700c2343417a810a836700cc0178d1701ba31742038d1f0166338c2ec803907be04ec09c83c92056127c658818d807a03ca06ec13901ba347c0b0802f0b36345a06ec7ff006601b4275841300a202cc67185d900720f7c6208133036601bc2518cf10fe607bc0348f53036e1fe402340b381ba0114658803f18ba009401983df005e345c1aa853b00a202cc68f84051a4617342f6886d079234b424f85e50d261fc47e3818d204a34bc373877d0885063606e8033005e345c0598d1f080a348c1ef803f18ba17bc34987f11f8e1854262800702760632349c03301ba00fc62e8051004a0f7c03745ed806600bc68b80b31a3e101469185ef01ba00fc62e80451962001c1ef813b10f23f1c30a84c5022e06360868cc68167037401f8c5d008a02ca06ec033005e345c0c68d230812101462e8d1f038e0372221c7b10e490636019802f1a2e14ec2a2818d18ba101c22184b90bda00bc68b8033031a31742038d1f088634b43b685ef0d2632c2221c033005e345c0c68c5d080e347c0e28d0d0886049c6584443827604e416180f0831b00cc036860b0886104a025c21d009502ce0928cb08097030c0cb4033806606340318c5d005a02cc67f804b0092001c1b08355027204f403787f31ea63dcc353859f0bde0f1c69184250362338c1098fc3015a3db2353c033031a019c64d804b00c63174016804900de1fc47e388831a560c3446e8069198e00bc68b80531a3e166c243802f1a2e1a943668e431a45)) (q (ReplayFast.packedGroup 6 0x12c02880c9004e04540d8807d00de1fc47e385eb045605f40fb88831a3108ae028806f0fe63d4c09c813d06ca07bc73680ac822b0d841ad824f018206947e7817d03ee08ac675404d809600bc01385db0c761b1c2ff81150d021a0c212843b03de083c131805100da013403787f30fe23d4c06183c70b3e3f3c22786a3191608741249009199d0456017804b01920452131c0510945045609c813d014e19fc05240b3802e3fba025c02f004e011c00b8015016618ec2ff87fd008e00bc01380b3022a019c2ed85ff0c761b1c028806f0fea3f643f880c300960d841aa868303de0844351821d04c640240e383ad19d104562ff863b0d8e0d841ad8fbf0bfe1b1c31d8805008d02ce059805100de1fc406180470096009c08a826500d20aec2cf85f518fa33247fd811d16510aee028806f0fe23f1c2a385410a7615147e783db05763dd4664844f099634642028d208577113422b8c95190a10142658c96822b014403787f11f8e030c023806700ca04540d283db0576113446c8ceb196e10142658cec8577014403787f11f8e011c03381a507b601940618cf30ff633220d2c5f50bfa33ca059c05100de1fc406180470096009c0178091034a02cc033806508fe0bc47e380c300a233cc66485fd213d02ce0238265016605f456841a5805e009c023809100a201bc3f880c30096176c36981a504ca180c028806f0fe23f1c0d885eb0fe63dcc7a98633037627147228b1921f2404463f42658ff226bc80441a5808e0d841ad8634822b12847e785f519e5024600a80170bb618ec36385ff0b8a18cc2a0835b1f49012e013802f07ce024467c804b005a069468082bb008e045413242bb805a03241f38269805e04e409e80a7014a10940f7820f19a2176435541a5805a02441f385f505bd04563008015002e176c31d86c70b8a1cec319404b812233e406483e7004e00b4025860104ca2612025c2bb004e00b41f3836106b60af402581151922019c26d8015002e00bc2ed83550a7618ec36385c51f2a1b9c34086831a0610940f7820f0baa1aac6684115802a005c016809119f200bc1f38051004e176c1aa853b089e01bc7e787f30b3e17d47a983c71a02109431d86c70349012e0138269057a1e04016809119f200bc06483e700a20d841ad8115036601bc3f880c31f8e23f4673804b1922220c2278d0107ae1b1c35184c5203e1d5a15ec02d01220f9c68285f9057a340416fc3dd1f9d0af6028802f07ce024467c8027005a099415e8d050bf218ec3638fcf089e1a8c1248c90857b34142fc813b19ce232465c8429098a0f6c085888b05a2413443d42659a0a17e4028806f1f9e1fc42278fc71922019413242bb804e09a4016809119f200bc1f380510bb6151c1b083550a76011c637843f002e00540378c19085a1fcc3f88d011ea6030c31d85ff21360f1c2e282110baa071c0d88d0319ee339c37382df1a0909a6048806d081d024601780c907ce009c04884050d2633ec01680510a821514023806f10ca1fc435785f31a0a030c7e3860111fa339c0d0806909c61d5a048c02f004e00b436983e700a2176c1b0835b04d2109421d804700de0aec3f987f119f63d4c7e380911cd6340466888830362136c6484269805e0f9c01386d30bb609a467d82bb805a014403788650d5e242c68242698da60aea064c3e7000e011c02080c9195200bc01385db00a2048c67b81bb057a339c680847111d63242064c025004e032413483e7061a06ec1f68123000e011c020802519660f1464143ed9a1e324c1e2c5f50ffd0d963f987f11ee63f1c1ec859f0bea3f0c672430d800e3fdc02342f1889a275a15dc59b091109a601380c90c06001c02380b9005d03260648007008e00bc01385db057a001c1f3802519e611c42fa87ff191d03260038027005e064c02783e7019209a423889af05761fc406190088577009403742698da6001c02385db0c760aea064c007008e0bc41f38193008600bc01385db00da09a4207863b0d8e17fc1b280c885e3001c023802f004e176c1f3810704d20af631d86c7057717fc064863b001a003c3fe4269832600940038471045632541e18c9c8457013c0c9806f0fe2030c7e388a508fd041e0038047080a1b4c21d84828173003400785db06aa14ec31d86c70172032634080a10d0503162ec8cdc8057039c0728a2e804f0f9c0158cfd005a041c67780270bfa013c03780c520821fc2013c02b020e33bc0278027005a01b401780c900de337c3f985e3041e06447a981db05760af4657886d1a4d041e0158027005e04e409e810719be04ce10780430149041e02880c9008232bc2ec8051005a00bc03781230fe61fc46858f531ee63f1c1e4886d2056060424f8d271a3a0a642f0878b0e561b9c694902505e103262ec802d027204f403784a30fe607bc7a989130159031e07381808057009c017802b0c76041c016806d005e04e409e822b018e029c34980a5026607bc107888101920132099c4251001031e1158133010e00bc09c813d1ea63ef421280ad041e031a133c20f014908ae021808702663d4c063413380a20f12063c5cd026601442f7806f1f9e1fc41868fc711ba0f6c063879d0f3e30fc0b587dc820f00bc02885ef005a01bc3f9830d1ea63dcc46e81070456173430986a5088508ae212843b1f7a33e2083c02f03de) (ReplayFast.packedGroup 6 0x2e4a033c04d004e012c002802f00ce01bc3698603012202e43494091837631246298c5f044e1d9a037c02700960134624802518b2314c62d806f18be089c1f7845708262e8a037c067120a00ba033c02700960134624802518b2314c0178c510446015480488391112019c62d83ef11d6414462f8c630d921e9a033c027009600bc0128c59009a312462880550da60f8c4758c5f0bfe1b8a02dc04b004e001401780070d250136013804b000a00bc02680070d26009c025804d004a31640328c4d0996019c62885fd0a821514271804918a614ec62b83e9078611d44648c5f11162224631904d11ba181443d88c105a2315480a859d18c216344698769183a316c3188c32809b009c0258ff70009012e133802f0122011c349804b037a01ba025c091008e3fdc048804704ce00bc025804d07be05f409e836102760d6c126805b099a248c492802280b701341ef82670122016c023409180e2013601285410a8a0134023806109c602440648cb919f6257c06f40c9804a0134023835b00c60d8402f824d019202442a0854500c2138c4af8fed196e088c64240c98a82151403084e315022a2407c8a468123013402385410a8a009403084e3005e0244064835b00c60d8402f824d19ce069415d40c9808e017c1ad806306c209344d78a8115120f34542404d84ce009401785410a8a1a4c025804d130a018c02f806109c6000402d895f0bfe180406480dd0bd9016e09e8139014a07bc7fc8425018d0136133805b009a01d2037cff9005e04f409c80a50cd607bc212804b04c600944af817d00de337c063c5d90d7101361338ff9005e04f409c80a50cd6012c1318693004a018c02f895f009a03240be405b804a00bc133869303a24362012cb7d00b6009c099821b000a0f942e685ef18a6041c62b8dfb11ae23547e381f71ee63d4c2e680250082010c1e48c4b018e313a0fbc027000a00bc0fb804907b2113c62480670096075a0fbc269089e3fdc624405b8266016c0fb4269827604f44f789f10045016e099821b16fa09a41ad806306c2017c12685410a8e0184133802f0a7615142f782bd192a323c64283eb0d860f0c4648f75194218ec019826300b6319215ec13304360d6c031836100be09341f289b684d3017c67c8c9107d63fca10dcb7d020e009c62d8cfd02660d841ad8d1503ee018c02f82690436093439a861083ef41d40234133820e04ec09e83df02660b7c203826703ee33f468a8269057a33bc0ba80231e86241c64c42bd84d2016487a426980c6017c67780591931099e003803b008d07de0fb802f027204f413382bc83ef0af41ef802f06c204e42a0835b0a8a04f405280a703de1094335817d00de018c02f80610192093401984e90002173c35c406f827204f40538425014a07bc09d898500de008c2e686b9015e1b0c4a9406f9e8601ba0beccd1007209a2037c175009a24fc0fb817d00de346402e88ea85bf041c0138c5b082217bc013800518a60f7c132c5cd005e10ec09c86930156010c0f78c4f03663dcc46b8ec882670f7c0838027005e04cc1328c5318b6314402e82df0d923f4462f42df84ca041c208426584ca0af6038804684cb09940174133805e04cc031804704cb00ec13141338d4a0f7c0838027005e04e40028c5b0bde104421d82630156010c72181ef189e235c08acf730365041e083862f004e041c2058c53080a0f7c01785db022a3144132863b0bfe04cc0e38c4f00720af441288790366200c73542bd8bfa01740618ff1032d04ce2ff802f0c76009c205840518ae00141ef8139027a0b7c09982bc85bf00142ed81d302e6083c02181910d060b7c8684115804e041c205840518ae00141ef802f0bb606c40dd8115057a43a4373863b1fca0b7e62a8c5306aa0d6c1dd86c5075a278215ecc55189e00e42ec854702760d542a0835f0a8a0b1c6308e45105a21fc1e4886d093e053c62541158376102c0138c63080a315c3188c5518a60d541ad83bb0d8a1d841d68c08820f00bc2ed854106b6045408386030c661e043de4107822a00bc2ed81070bfe02444fe8633008e083c3c6907503a5041e08a802f0bb6009c1b0835b049e0b7c083800700920af402f89af05e20c341b0835514c20724108430d83922a145468a8108ca2df447242f1805e041c00380270bb6045416f8049057a1a4c02f80c98192151c2a0853b0a8a33cc68c8d651ee903264d7836106b6093c06442bd804e00bc09c813d000a317c62888d904ca20cc21d8f73015a07bc1078c4f036700e42ec8fc2820f009c01785db022a0b7c02381b30076041c13241b3805e011c08a85db004e06cc4c289870d0210ec15e42df86c20d6c127835f0a8a314c6808ce7034a0aec0238471007632440d9898508ae08b431989a71352245215dc05d1a02017c0308c910bee32e422b822d10723eac59c4115805e1b1c3698027022a011c15e826300760aea15ec471057a33e46808ce7192201741f088ea857b011c83a82648577314c1aa835b18ae317c22683e1037631541dd83ad17e10456017800704c60452132cc5718be31441f083c284c704e409e80a5045719dc0534115804e00141ad8355027207443c1402787ce009a064c0c1150a115c0be406f99d6323c2288cf2809b0d841ad8fbe804f00b4013404b827204f41334027819200bc0258693009a))) (q (q (ReplayFast.packedGroup 6 0x425c39f8364963318c40ed4ad584ce0d741774a2f91ee2042509c03f218508c618381930461284628b879893fb0e5c1d7434585261c1c249423b8476085211bc6491f5108ce11b8345046527664ec887693f303a485849f18e2e1c1c27449eb8abe10724ecd0e1075d275e38b8798938b0dc42ac80e9028526be01e80f089430e6c25042a99022215c15449a9821215fc172907102ad269e13b8f60934b3d2415649938e2e1712432c55f06f221940d2499180360034053498d877e12e24c3c04300820b12274c69f09d1261600380f29307004400380a892d70e847a6495f803a003c052494fa0363f02499c393075d1a4e349810502022da22ddc5bb0b661d5a492c6090ead24567738eb103fa376203ec25300fa093a489c05f1fed0916122900c922315a425c490d8b661a0a483c37b1ec11d9e1c390848b1b16343b38c0681db15c41c280ec853b1ccc14e49058932152247fc63100e923f640e88f7901604b247ac3a7213923ce16285e5059123b6316879091d7078445f487d8afe13c443e48e58ab619343d2434d90420d3246ec1d503ba018c7b2442188420d8a469c50b1e4123463a28308919f18ac3cc48c98ad210f245fc68f0469229613f889c914318b43704865902e219244ec3a3077500962ff802491371ccc24682bd8afe0af2446c1e304da084a445c55901ca050a401c05f00c6093226cc38304f20ccc1dd8185066609e41c18802856b0e0c2b983c521220afc15a84d902a1221e07290c6910b0e8413783ba91070de4793487f892e1cf4384867e90fb123415e486d8b0e41e2432c90d0f4921466be87a31af508ae1158210909f018408548458abe0bc40728844909b12742a448459156431a41ec85b101920d61458745060d20b60308110831f063c0fb48278e6e2022402d07105d5200e1ab8359058a213c798480183ba07543ffc0631ff902de03180b685bb0ea416e47fd813a08423fdc4f11e551fe608082e48fc3028c3fc45458ada15122c6c58d0fc11c0e47687028cbf0d74166465d870e1f722d0c65f0b4219723fcc18504f607c216ec6a10d3e0b723fbc74520261eba3fac71507891cd638c87348fe719d484847f19e5e3e523f0cc390fa230da3eec6731f2d1e9e31887988f3f05e430c479d86ae0b123c1c1e706c508be09b8f1d108a08bc43341ff8c9e07840ff45f9814617e23b6c62d04f606140ea476798061f0c60240ed81da433a3a4c2010e7f210440940f9903e3c74410884710e203e239ac18b059505360a680a321251ca639282c88c6b03ac07680228c230e9c145862b0c6a1cbc3a286110e721a5434c8307061202cc7f2802102191b0e324843c8d7316047d646af8b52421a356c04120b11aae0c282ca8d370d741a983610bed1a4e5f28103168519fe14786f28c73284450985c48c6b0a3c3848f8e8c330a3401146118e321e4216ec3831e523cec14785c4846b1ea41ce8234845f08bc16e81528bf315c40a844db8ea6136a210c41f084207b22fbcf3b1d4e0d8a2f9c193017117b631586de8bd70a3c1b145e98b5a16a43ab45d591c620a2158c3830561172e78f83ae8b471bb42e2459f88761212158c21305620d8a2c6c7c70f9630d22a2c0ef02a113a635085c489b71d3c2e244cf8712028c10b44cd8d3e387a251c871075d0996411826489430424244c57f02ad11d639f87490b8911c6238847488ff06140ee447584ea1b6a238c6970d361712201c3e11d6909a61d0826881930f94064405b8806016a228c5f10fc111361ba90d488970fc4432444780ae40f2221c3e51b8901362eb804c88530dcc44e41558afe055220ec37120a510161c1906480cb019408643ff8072111a1f6c03720550fa602a9068833f09b40cf43dd86ea0d92131c38704c506961bc81a487b300e473543d780ba402206ec5e301b9019e15b8066878f0e0485943c58ae643221e1c3a31f363b1c3de419f87521a840cf8f3c86cb1574873430d8aba23dc87341a18342017c0eb42f18aae03941bc814285df066c80642e98e7e1d2433141138b0a044a173c56308f6167216fc1011e2d0b4e63a8548857b3e640ab42bb8afe040c0ab426984ee3cdc1dd4267874a407a132c4190aaa14ca131c7150f5907de1c181f684370e0c19b818503ef412483241a58abe05120cbc67f1f2d05f62c48166829f0ea434e87ba826716043de87b907221a3482a8158820f1d0446740df86920e4c06f83ae81f30e4c12d81e1075e0d3406fc2d3045d0376021820f032103262f7802d0b9a032417784ff09ee3df41e440c9805a235c46a8f531f8e0f24278861481730ba41a182e681230ea4060406f8f3a1e7c3ee4067819a3e2a02dc5cd0c721db44884059820604145a3404d854e0602025c27f02bd009e7db8196804b18043e0400580ce012c013805b18ae0134624802518b2314c002844f07d2016462881b1189e316462b83e90a8215142ec8039081e06ec62a8be318961ca462684e30c31019e025802700b6315c0268c49004a31646298c5b0d860ffc225405b804e012c02d8c5b004a3164629800507de17bc132405b805e01341b0835b00ce094c364863b21ba093402d80270096001421d802518b2314c2a3813b06aa15042a2813d0bb606c484d8681189e07bc01c83e3088e127c25284a718c2312c0dd8041029e31541dd80230e2a) (ReplayFast.packedGroup 6 0x13e3688d3907ca1b4423e86a50d92377c2e480511ba2016c6d08057009e34a42f786a50ee2183c46a8fc720a2378c34e8ec280b7018c12488de809f17bc027405187ca34a42f880510ee2183c46a8fc700a636dc7e0800b05a90146030804f9b6e166c6ed8771206e014a016c47b01561b3436486d10d4a01440168ddd1ba2377c1fe804f106e1142016c47b0d92016c2cd80ab019200b43eb8df480b711f423d86c90d9a02ac02d80510da2166c2cc8df3015637542fe8df700da29a45678a3503ea07e432586550ca60f740ed8add101a204418787b1078e1eac42d8857070e2af437a802d152e096c08f844b10ee0aac144816c80b70fcc696405188fa11ec36886c90d9a02ac3528d2f0bde0fcc02d8ddf0b92184c46a8fc719ae34a430a84c500a2414402981251bc636dc6d582f300d23de266bcdd9025234a202dc47d08f61b4436486cd015634bc22d805a92130924060405b87e61a9466b8a6915a22b3c20c805b035a34046e5405b87e62b3c02d8abd1212340601687d692130eb46f4405b87e617bc35283c715ba1954484805b1a0134be6fb8d2d1a5e06b46f3859b025237ca697cddd1b9207d45344d2d87e234ae2cd8df29a53166c6ed4d259a4a2c4c32a8ae69a4b19443278aea9a4717fc30381d6804f17c40134d21872e0d9c14283af045221c268fc0e5145e222a475c0b511d5346e1c38565210934661d187bc9a2f04047d6831311f923e62ec88f89a2b17f47f44d0f854e3952686c58320c1129678184a51e1d23e647c83ca930b004c4c24d0786fa0e8c7cf83bb04de1a8a682c3590775340e6c887a31b2905060a08f510b1d13762a6857709ba431a680cdf50b3637ba67fc56702a133f62b085071e4133ee441906302ad33de20e9063057533761c087dc8cb3154c2a68a3b19ba196451f8cf7148206543ea8a3299f30ea43dd4cf78aa619643e78a3e8cb3154c66e854d14761964339873f1482152c85687d3146533d63338e1e99e702d482a48bf816a22fa678c50f02c1050e1b88142906b0cac41a4611865618423b6c3370ed9032602880c8812b015c04a4c6587163192266c1eb0999013601a804c99df0dc486d4c9786c200143248355042d0b5602e82d4861b0dd41864bf182762fc20c7c5dd031d089e1138e271c7208947154227844e325c76c4ced803203ca675c397057532e665c8a4699cf004400380a499cb0f9c671c3e51b1d337e00c800b0151336e0b98cda99bb15442a98a428a8b0e142a246598aa6153c51b4469927a11a449b45d58baa196266dc17704253366324800499a3153c2a68ae0909b17848178688851b0a344264ccb8b5a3d12426c28f109918d61c2879f05920b1c0b98634887b15c421e4cc999922912652c1731949332651483dd14a1331e12d8a808b4f16a42d340d7821e035a65cca7d09422a22659c723058d32c62a8854f15d512ce2818eaa895f12cc2574caf88623bd2654cbf7170a0f745934ca582ea074a650c357069e0b3264ec81902ad134614584d0992b32545264c9b9e3a3eb230cc38502723cec30c8362993313e457c4227844e088c76f4c97845a3bba64aca4504b6291a649cc8f1aee048c7284c9185921b9c394c8f30e51323e7718d73024a393a645c36906da29e24c9c31b1551242632a8377121108a61ce813704511c1e3838992991317042d7872a8e7f15ac39f4365811e19441b24c83873a0aea640c3c520fa424263fc56b1f461eba63ec12d100e202442d880f05ca0cfc4454c7b89ee31de08188fd0575269637e89a484533c7442d886702a608a41714c758bb617843c84be5827231d2594c37f16511bae5f286ea98eb15cc3f84c4f8736313a639c31b025d31c66388e310ee238ba638c775200d30761968333052d02ce60e80b30b8931be02f88de98db178c0c84c698c3e1e5a633c37f180d1ff600c82911da91cd619b8734830f061c3fe42fb8ada12ea068c2fb01a127661c989d88b47002400380bc81773cbc2d18548816702cc00e80ba98cb19ec38887ac81a30344631c6ef052d318614289a9873626a262fc56b097117e61c485f88e971d2c0864c5d87022e1e1cf8b86854b0a144d2419587020d220b6c16d054a065262dc4970a91315e39e849709c131564c1907498a7087c1714c5181ce431a627c81d10be1fe2626c1e106de1f6a625c677099d1fe614283130ff131261b987a4988f21541564c4586260ab2213c009084d1bae37584e88143061c0504c4387164202620c3110b9530fe1c58362987b0cc41834c39831207c261bc41f0065276618889d8986b06240ea4c33842218ec2f18680934b0dc44d289c4983b006c00a80ba817f006400980be98330c4c1724c13901e1072608cf4908390aa61b1817b05060dc407182a9083902860508210980f0e8c5b449f986e227147a489f8980b1bc424c8296980709b40cd83a51e7923fe47f81d297e30a541b14be58b82008414b4be38032002c0534baf8032029a5d1c37d16e9065e1c58196972b3ccc4e24b9382e605d40ea4b87865e0eea1a4c56b170d08c61a482830461269607489a4971309e41be8b3096ef006c00680a4967315bc59c4a1383aa284c0ed4b75874209cc5b4c33907752d0e1c087ae967319e459ac7110f55000e2b78f970f5e199c33c800296630e7c594c32d07751cfe38987aa86cb)) (q (ReplayFast.packedGroup 6 0x3d9446e81d3081618ca261c0210b820ec460e8362856b42441c6857302a2083c09c840f07620ad2207c79d07750f260dc90910b7a16bc3428279078a0e340a483c90986103c24286570819103e242840e898716bc01085c1096e232c417865287930f241e241b984fe0f148488675071a15cc3eb8151209625342db81b9134e0eec1cf83c90c5e23721e4c021001e24dc08a84b709861fd407b41b9878a424433a838d0ae61f5c0a88cdd0d5604e4010800f07620afc07b8349166216bc2e088cb022a0afc06c85750b7a0074033836303da2384317840d082643341e481b904a123864e389b512ea27dc2818d1691bf19cc84846d78dae121a46bc38b0cea1eb246ac38b20b522ae4e288ab09592346675810311f922d60f08235816a08d2444c461211521de33a90ac906f0e0444e483581e212fa40ac3a3217909962c08137091a099467547d7801e007466e87f301510bee1df82fa8f130e340a8465f86f6197a3b8c28b074e23423b2d0f903b11bde14283150e6626a2355c1390ae63cba32fc28b064e0b2230ac62b0dc1168619b86aa888f195422643ed874e20d20a0c0e50281015630783ed022a197c2d080550aca18542de85af088e0d5432d87b10d0a09b411c90e8888f111c32fc5d500a9196e00b800f1ff2011a32bc1d10392194e68282108c97118449e44a5878e057a02ac953022a16f42d784a50b42111c3408055005d12962de85af0b0a16742b186810ac2254c31b86150b6e003c2e0801d12b6250448d8945014e24f402a84611bde12943e5808f0e4a1e244988d07124118de09c856705551856307840d0c2a246c09c84468c2b183c20685990826174423b85bd0b5e005c00e813f047e18542238355008e1ec4342827902bd1856307840d088e183c20684770ba2104c00e813f047e256c2de85af0d02005c1aa8361008e00bc2e481c10431184e2c184e08c1f045449b45d58aca3dea2e8c47d081917262e489fb0caa26622e4c64d0c9e263a2d0c477126d129e2c184e288ab0e847e5445183ea06ca1e4c017003a02f208ac11507be05c20d8c101020a25ea08ac3e707c604520b1c5870a9104561e487a1094e1a9422a85af001e007467186d30dae1b348488d911aee364c31b81151ace06c43b28d6f0fba058c470865b014e34ea08ac5d1007207d42ea811487b31c4c2d043c988a20f243078a1707b21724506460f88a20f2450d87c713ba280430783cd1419183e25384550b0e3e6c366850519c50f2622a845107be0f2424045f58bea289c3e685f113c917d63e287d313d217c619985ef86f6227222ac3e308a90f2621284a70d4a16bc00783bd0b820efc00e85ef0a02338c36986cd1b22364c2fa86370be20a641e48725093e15a47af80ef088a0b0c0528d6703de00e447c43c99b22174421283c91a06365451389171416195c37b88148be316bc2e087270792340c6ca8a2714161bf44e145ef894e18b42808ce28b9f16bc00783ef180e0dec0c845c9879a28022d0c3bf18bd129e22883df07c6121c22a43d98b0e0f62228c3e308a21154223c3bd077e111a22ac3e707c2361a228c3e718b1113e13f8b688897158c86b44478b32100e2ca854887ff0e0c0c2865f1e610fce145838320ed0fbe1be8279180d05c600b800f00e905be0b781710fb50fb623e83db8c5e10321ecc3bf113d0f262b4898c85ab036444142d38b2e0aae2c28f2e84d7161417341f98c0a1b2c37141af8b5216cc342416d80f2111a0b1c0c3121d03262e9811480ef1ec4848856502c501be01c83c880cb15945a1405780ae113c201405b891a22d4863405592b6193449e405388620b4a027cf9300c900b63d185a0804f11f423d86d10d921b34055802d004e37dc6ee8d3d009e014c6e481f514d202ac02a40539bba11f4029805587c634aa029c1af1baa00fc6d285fd07d220e4444859b1f823454028cdf3099636f2027c6cd004e11ec055847d005a34f43688ddd0d9237dc02f805b0b3637cc02781f508e63722027c3e30156375402f804f1b9200e40d983ff104a127c253807704d636bc6de80091f65013e02f8472804f00b423d80ab00a2009c1f7859b1a75009e016847b01561b240288d3f0b92013c35285ef004e34cc02a80571a6e166c69d87710c1e23547e383db00a641442628d351a820c0c0874027805a11ec05586c900a234fc2e486a51c46009c4848d36804f0174013405188f602ac016804f0d9211f4352805100de0f940648dd70bde17340b640c98b9202ac1f280c90be205b630988d500be09ac00480748193166c0b68dd30bde37043b8803f0c1e40cc064411583ea3f0a037c05108f602ac016804f0d920f9423d80ab0d4a01bc2e7816d0be201543098da711ae07d408a416d8b9e375c0fa85ef191a06ca037c6a502da375c7598da680ab0154037416d8b9211f435285ef02da367c01f861311aa3f1c2cd8fc11b46014c6ce416d8bde172423e86a500ae01bc6e0803f0b3603248278dd28193166c7e08dd300a636d2037c223004d014623e847b015600b402786c90d4a016c0d783e50bde01446cf8dcb00ae17242cd8dc70ee2183c46b88d51ea63f1c1ed84c500a641441f68db31b9e239c6d440518bde02ac22d816b0b9e184c46b88d51ea63dcc7e3806f036607d463c8da700ae39bc1ed845308aa00e41e48eaf07b1) (q (ReplayFast.packedGroup 6 0x15a431b85b68b8304542b481710c6e07242dbcd8b07ce24da2b4c2d3129a16f42d782370d0905c62de85af02e215a43424171822a18dc78383e5126d045631b81b10c92045436c81710c95045632481b10b821b7432486370b6e16bc08a45c18c9218dc2db85af04fe04562e086330b4a1e1c08a464b931627b432889f48a130b4c28446378b7a16bc31b868505a606c428490ad0a6a3e6a2b4c27f0ad118de13f862f0ad306c436f40fb8d1203ea225c27f0db50b4e7cf81b18ad2253431b8569129a06c41de82d308f6158c225843f0cee257a169c1b102be09fc2b4894d00aa196c16945c98b9633aa0a0c4fb028115a611b81b082e305c447c452186fe2dd20d8c1b10a42246c4a645218362116c290800f077a158c22582ab087e19243b180048a4306c44a9864b128106c629086c30cae003c00e81b10c6e15a405285c88ad315944ab83550f6106c60d889488a43195c36185bd0b5e1a0c11e8521048224242c2894c8a4306c4290863712422532290c6c30b7a16bc34286570ad214844a645698362248211ec5bd0b5e24a434241b183621b0c32b85bd0b5e206411e83c70ad21a1240cc95f0a1217262c285970b7a16bc34183bd1e5e111401785c18b92288c4d0865113fd15a632b85218b3624b2284c94d0482226211ec16103630e8c2de85b70c6e0dfc4a68241036220bc351827316520efa0d8c637129a090432b81b10a4618dc4a68241027215b479785870a4106c61bf8139074617041b181b1003a16f436181ed047a18dc4a6824106fe195c275851d0b0e1aac12083a30e720eec199893d0ad106c631b894d003a16f4361813907460dfc2e0836303da206411e8657001e02a42d7868509d615b4284815101b22ca41dd9091061e23242c788c7101606c409645c18b8216f42db82730d4517061bf83a30b81226649e894514451b0e361889907120e8c2de85b70d4609bc09c81e306c6170601085c1183a0eea49ec7c90f8a287a44cc6c30c6e2522361c5bd0b6e1a8c007801d0d86029c49e895b12de22644a6496f92de0b4c32b496f8d8616f42db896f0d45256e2de85b70d461b0c4ad895712df09b432d495b8b7a16dc35186c3003a003c053893d1291255e2b282aa927b078c1d485bd0b5e00842e0837d04de196c10b83630d02307449e4949929a090449046c392a6065c2de85b70d46195c0af826f0d86253412089458f921f3c51346c3877a158c15580050b361b0a0a2c37503f605121b2c37506c924f61c083ba92631944226411580aa253412081148caf01544a682410cad11561378454925b16f42d783bd12be10fc1ea89298ade1a0a490c92113c21f3c4f249218faa1f4c50f411580aa253408a89f50f9e27da48bc1231c81226644c8916836306c44e5810312e5245e4f087cd144522663e489168f3b0dec3ce4241846e09044a943d996ea0ad2120c89907b215ec11b85890042005c49883a3217a04344a484f302c21f241bf895b069209043fa8945125a10a4494491b846e254c233894087b316240b3858902c2246c1d1823707b225f43dd877d078a1f244c0491b86fe08dc2de85b716ea1a8a120c5bd0b6e1d14397832f170e0c2c12086a287b30e8c85e897b09e6008400b810d046e25f408a897507b204144b987451e8d0f66010800f0f9226043fa83d912de03dc4bc80e71c81245e3ea89e892133cbc1ad83550f7a1df43d748f987ca3622473c0e70a9a431a11bc899046d11e623c87a8919718bc03a48c98aa2153c4ff48198af215ec4bb4569940a27544e18a0b130215e4214c0e71a2d08de11b8589126210a44ad81b902c1111e2c78f5119dd10a64658941085224f413f83ef18ce2484223891a88f320642c744298ad211e421489290b9f0dec2884569802e003c03a827f067218b42e781dc8853003c1de801d085223242b48677087e02942fac37f0a2309fc603442985321e842d78021001e170439680f7128a039c37f8e5e846f116c28885f5126233741d1895b11ce42f44a0894908c624dc315840d0a2e251413f82370851239e66e88e192b6232e3e28956905f04e42b88f2e8faf0e7467b479d866a0eea2fac5111262337413f892906f6301c2fa45118a2224f2329c3270bdd144622f89408987038c09643c98f52106405a845f20a90efe1d0827307760ccc3ce897d139e287c4de86f70b0e283a15ac1b9129a0ad42888953077e0f243e789ac879300742de819703da0e3409c85af0042003c2e083c8877f0ad40cb8511003a16f40f6838d027216bc010800f0b820efc1e4c7f503220a5c1b183390766130a1dfc1b9056a065c4a68953077e1f3c4ce43bf837225344a983c9037225344a9825d11d60efa307c3a306c514461e281b92122253415a838d16620cb41cf81390ae6065c329800f004200742de81ed06c60a2c0ca80f702a210ec28885af0322183c0ec841105f21e5c39c851a8c1f1e1c318860e8a23008400b800f00ea06d40e7840d0efa1444086830a8ca7096432946578f3a254a329c6530cae254a3cec7cf12ad195e3e7899d12fe23ac5014653935a1f3c4d543c98f9e25fa1dfc7cf14050ad60dc9091078a15cc1c681390b7a16bc01085c10d0a09e41e48151040e083c15a83bf170e0a5c1b183b10987005c2db8f65001e23fc46e43bf8b6e16bc00b83bf191212ec26183bb073e) (ReplayFast.packedGroup 6 0x1a0466d4765801a007c0ae80f085b304fc0af40a782ee05e4053876507720edc1d982d906c51d96053874b8672183e0ba800d002a05cc47f8b928bdb11f42f640a7814e143c00a801f1032087e3a1810b09c9029e493892f014e25642c28819063a0dcc3cd8947123a24ac09b83970576040c14287cb1036207478e87db12a2217c43890b905c60ebc10f89228b2b158428a859c869703940738960814f029c2cd8519001a005403a834b0a2a007c07b874b13661654072860f12c11d2e2cd8519001a005403a80e70b2a24d2307c519001a005403a85650b7205d40b9838d078a0544074878b0ec916561f383e11aa90d2e05385151285029e05390cb21220f141c68139124e1594006801f01ee05740a88943125e247437a85650baa0c740738367010e19242df801b08b6165421d84230a92122c09b893b127e155420c8581086639cc448834b208903a6006801b20de1f7405440a7924e003400f80f1123a258c48c894306e205dc0bc80e9014e32b40af83810c1d029e3538565111613f4278880d1e3a057c1c083c7128e160c2ce80a70e9627ba053c15f0b7e16c40bb817308ee11f43428211014e0ecc16c8f3a8e9716043d48fad124624ac197874a92db11dc2ce496988fa16724b1c713097d1a9e006801b014a065c4c840a7801a05dc0b9801b02be029c1dc82108a2f0f14032815e85c305dc0bc860e85b305d40068015003e04e44bd80f112d2042c4b182d912da25840808cbb196e328c16d812701ca333466089b916fa1e0428b8cbd198a0fac4d942d9803e00544b4810b02ea05cc16c8ce919a632ec65582e1054e344c688877d0d4d0b660ba817312e20a8465a82d9199d25c665382d91945258e00f801512d2042c006813912f603c44b889631362038c6558ca30242040c6568cf1139125a61ad8175002a007c0bc896892f7003400f817902e60b1c162871b01e51d2e0ba8015003e05e41d2874b201925e609c838d1e7525de4cd897593121bec4cf49739312038c4ae496f8b0a42e24b4c3050e971d2c183495f8e7e279c3e289e28e7f1f343e98a248c8f0a1460c453f8e821cec2e2873e8a730c4463043538cc214e43df85350a7e1ec41a986468a730d3c1ac87b10a72191a152c4db1f110a463a8892084a70c4415241b1874a078c129813907120d8c14882930362025c04e80228f83118482f446f8d3a1f02231c46315b2119c568446388de118c579495b9a4a29ac53a864d14f1255e4ab8d5f1d0a048c71f495792ae355408e8e5492af046408b8d7e915322a4430495394a6117c528494d9616117c57949498022001c05348cd82120c54399839b1199226e277889a928b1e6c2ab886883d707ac67a49418f52096c2e5493d8bba3d6249bc82f0f7924b63a8874d081d20b6416800b1f8106c60f1824d1e7206c410849298b0a3462490c5870f7123f647e8156923731bc7064909870e1eba470c5850aca1ef441787be919333cc3d448ab8ab203a4455487d820621f245dc7af0a6a14ec3de8f3b020d22661c58c4318ca1ec4334840e905f18143d8863b089520663a281128f3f0d2439f8351069e3e3c3dd86990b891d8e31686de858315ec64e858e841b010c10682c121851c1e26887568c6b18f40408422801f003c31a46c3801e1e7a30cc00f0c311aae0078c7e8d37003c3834003801e000a274c00f09d1199600789f085bb003c16e45f7801e17da331c00f0d35136e00784da8cb7003c83d4107801e041a174c00f05d1195e00789688c97003c3324471801e11c223ac00f08e90f0e00783c28c6f003c87145c5801e434a2e0c00f0cc516f600790d08b6f003c83644e7801e139a2d7c00f1fe915a60078fe48a13003c7d14469801e22ea225c00f1f29103e00785c48047003c01143bf86f6103a1dec5870e861ee217dc2fb077a2dec3268b7e877b19543278bc285f72f145c0865117950aae2488507097109061ae8353058906c600785e312d101560059018803b0074218842b1bd50076781842d1be9003e00e800f1299007602a85970b2606c2007c00f003906c60d88fe305550076120801c85a716143dc42b5896e0f1211bcfb50a39007611b8920802f0e9c3df400f85a6253400782fb0362005c00e80bd1f3a0ad40b041b9864e3dfa0b8c3a104de3cf208ac27f1661003e169800f02c100861ba888a801f0ef42b982d3037205c41bf81150b7a16bc010800f0f620f14342843b02a203dc15a82bf12d50ef6169894d046e142217dc24111c105c62de82fb0b5e05c434482d3129a045424288e1022a0b4c0d884810c56112a17dc2fb02e306540b883be85f705c42b682d3129a16f42d783bd0d0611140a482fb08d2145c4704469822a0b4c24343bf8d560e04169894d056a09cc1df443f8c561e5a1ecc38116d108f61d187ba822b0b4c4a6811507b208dc11e43d985a6253411b83d8887b09fc36f43d9822a003c00e80a5077a10f42de85af0d060f641de8115087a16f42d7868305a60ad413983bd022a10f42de85af0d0620bc1bf82d3129a0efc15a43d987020b4c1ec43bf96620efa11ec3bd087e08f41ea417185a608dc4a6411585a6253431b8469022a15a40b886370b8206f42db45c1822a15a42e080af0bb206c478681711db6017432581cf1dd2089446c88331ee633846f790231c6a09444d1464b822a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4037821912ce0e2c66d8649000a3cec1d48977125d08662fe8683015324bc00ac58501d201bc0bb817310c604e41c485670432336c10880150b3a05244a387130b0a03a42dc85b102ea05dc2e1817902e6074c0eb833b0d8e0b343dc87250a0e1c1a00ac0e902ea00340bb801502e6006c23e847b00ea02a40eb86d30425186649f891d016a248a1dcc0a70d050d2e2d885c30e4e003400f80f102e60d2c4b080c71c99011e074817702e61f7c02342e786ce25ca13ac08f0e920f7207cc5830a1e0b9a074c0f904ea03a44ac861907721f2407c827313bd18663e683b981f2252c13980f9075203a40068177002a006c34180a70c32218c49740f9877203e4074892f12b21f2c4a84713874e3cea341c68313be279c3e189e281f309ec07c4219814619dc10c43b9876e0b842a08f9b0b7e16e413f86a2860b158438940f981d2256448f89230f360ddc182892f0f9a1f1c4a589551032247449f892b026e02d407c87a8860b248c48f81e104b20ecc1db82e10a8224743df868d046a24fa10cc17702e60e2410c40e98772255418283b3125e0e441a7825906461f443e98951129609ec0748565074e247c3d8891d02be24ac1b486d502a204041d785d501b221d427588f687730c141d9891502cd0c1618283b9125e2574424c97112a10c164ae8951060a0edc4b8892e860b25e4006801f02f205cc182899712c50c1649383051e7625e4006801f109203c4655484992f2038c48c430592ba2544182892f04e609e4491891d123e221449f4305861e25e40ba800d02f205cc1d5899512c621241c382c70e423ecc4aa8305063224aa4aec97904b209d413f827b125e25744af830f04b209d413f897904f624bc4ae895f001a007c0bc8173132a258c1c38997858e1c840794995925e0c74493495f925e248c1ca83af10e23c7449f87a9123917f64af85fd13b5263e0c4888c85fb1b7c31d86e0807f076c01f81d485ef0bf417b836292d3189c4eb45338ab61064299479f84e23ce2389c51312d104460058007022114fe29f87130f3d263672b81171b0102b61cd80ac910b097447541ff84ba07fa424c38710911d962b087648ffb0df4442446f875211ba0dcc39f03710aae2b082aa8ee30cac3b8466386b2198a31ac4390c6908be1cc822e84630d0c118414d8272053206fc33f01bd1bae09d87fc86bf05e4375428d86be0a324c5c36713b10a7618d829c83ff0ddc0ff418f8bb6063a4c4c39f16511fe61cd87f89303161c49687bc92ff161c4bec381074624de49b8f9a92f7078c62549678716259a4bbc92304be25424bac3a906c525761b4836b12b921260bc8173109124d649a804692e70e5c62084a084a71bd412949718faa1f444a5891512a9259e33a8cda92cb09fc0b4496382f205cc84a49478b7e003400a801f0b86006c03a850d0a26127481349438d921b5412849159a36029a44dc17902e60e0c162473f866e029a31cc7850efa0b2a280c48d11550ae62bd8fac83fb096c1d740ad8212226a037c04702be01bc280833712aa011c4978915008e24bc0378501065224ac1c9833712aa07f415c82bf123e0da4187800d00361c842b9894302a213fc05480ad075e21c478e892b002a007c0b3891d021604042508e7d128e143407486388a03011c0fe806f0b62170c280873f0e4e0cec1d389789277096c18647658b06141c2ce41fd8eca25540fe8500922b1f1c4ac41fd83fa1f1c1e2895891ff04043c4c4ff1a3d1d960378337014e011c497816912960f143e689588e7f029c0b340ad8fba02b2341c683144a1f4451046838f8e1f2c50e46398b7216c40ba800d002a05cc03a863303ad183e1c28cfe8bfb1cfc50a87c714311406023815e86970d2c47f89b880df011c037892e83fb011c497406f8c1e01bc191895480df183c0fe8955194a2e4c0238175001a00540b980750c5e102c0568eb11dae3b8c2ec85fd00ba13fc27b8f7d00dd07f6652800d002a420a0fdc5730f1102b6497891f04c22542023c3a3001a05dc00a8179003607ec1c0897906c6001402386491f2e02b20fdc1fb02ee00540bc83b503f907ee49d81fb0c72265c4cf837b0a02266c05387c9132914064cf837b0b62170c3ac89750e4e140231ccb9306f6267c2d885c30c5a1c9c4cd89770a030dec4c4837f0f8a26543b289730642396a0fdc1fb127507f61b1813916ee011a0fdc37f06f61a0c0ba817902e62ddc0fd80a7172618b431881fd12c61dec3c38c3d122a25641bf837b0b7e16e42d8800d003e170c32789bb0c72259c4f980f101c60c4c2808e56922b274c32789cc83fb1e8c4ac41fb8b62170c0b9872712c607ec0fe81f512ca370a0fec64902e6259448a41fb82e607f40fd8eb112cb1e8c3b58a2492c7258c0fe81fb1d71258e6e681f51bc124ee0bb817912760d8a4b0c961144a270437e8a0892c325844dc86f9137d1a0e00286831e75258637d86ff140d1a0e4b0837f06f616c42e183b50d0625943934683923225944ac8b93124e1a0c4b8894a8d0716fc2d8800d002a05cc3b280750c5e038c341896292e31f144aa496592b22e4c31680a712961f244a849639cb239a41518e4a92c30ed4652493b801a005400d8139014a011a49ac17702f20df466d8cd906c51e9e19c87a684570df4006817702e6006c13e822b19b523fe07189649123) (ReplayFast.packedGroup 6 0x21cc41f885504022c243cd8c4d026e295a100c367078a424437a8649055a1f7c100447984a60594562800d103216143fa8b09107a1f2c5448b0508f2096c538876d0c5a0cdc23f85b7016e0b4a23cc00d10322acc0b28ac514ae04040878317066e39e2223cb090f9609ec582429f8716112a14dc899075d097631685b70f2d094e0af8165801a05941298a8904e600347cf85851f4e094c54483b900de2c241d1881915661e7454f8285062627e457c83390a2a25a2129c3ef14e207841298b0504ba00347cf868d14ae08d45774253801a2064559839900de2c242af829a82cb057451e400d96060a7c5848479147a05942238ac50fa61f545838b05001a1d1c14988d715f22a7c1298ab2888f0a7c5848165032e2b8c58184790cb228f41d187bb160e1f3c582887711ae2bbc29a856b0af2117c3de87bf15f2181434a84f9018e111c54f47bb87de0592226c68f016a1ea47b487c082cb11e45388165160611e432c8a3d053e2c243dd8b070f9e2c1466e8ae315de0f74226845f0af2203c32488c5215a163c2b58c988f770a7c58483810f762dd454447bb8f762c144488a568f770a7c58487a58702144223cc29f16122c0c1e29091071a15cc52b85e10af61e9453887f3032e19a45828ae30faa1f3c2a7846d158a2c1c1d1834908d2041c3dd8af915de1a8427d847915111e9614f8b0921220f142f08a5716061e9456283970fa61f541b48b07160a1fd41498661153e2acc0838311029e2bbc4a08a888f4b2c0c14f8b0914ae15ec84883c50bc22bbc3d28b070f9e2c1466e866115c622ec3d48a890d3a0a9444d48bb88be153c78e88c30966163a3d2c29f16122bbc5818a570af642441e285e1071a0d243fa87050bea2be454f8b05110a13ec0738a891a2e0ee43978ab2853f2c0c3e68ac50f8a2c1c3e48b050bea058214dca5706f204d457783a30f3608743d480b503c2030440d87db101e240c13f844f0672220c1bd8a9f05360a7c71481450f4922ae6278fac91332264438489b9f5a2aca44ccf1d0f522bba3cfc1e307521a74138814f1e7a01f4377860904561e7a448c88515dd21264e28af8908709f45c3483d8f9642e4582483588e213823d5c587092215ac3d587b10e3a0d3c1aa84db21be1efa417c381081d209e2b580a70f551d9e38d865e868b0f0c3c88621068a008a149c74511ea14f414990130e5e1a6434a8173166a008a149c29321dd1d1e3b38263070e1c5429b85350cda198445d810706ae1bcc3dc869902e51cf63a3873d0045124e2b587af0f560d4433c866705fe0a9424983b885c31efc874834f05c2152431e87b0862b0a1418a89a48fe31a541a947df810e03640fd474b83ce079481347498132027c00f473f873e0dfc2274727904e04b2392d091078a198405387138d320a42172c6990779037e06f82e48e1315ac27447038d3a300a356c26f0ca5009601286328d570c8c1ca893a8d4f159c09c8583078a42442f0866108ea0b4c34c8173018e1ba431a8423084e07ea34dc3a908951a0e082898a8ccb0eac16c465b8aca1672325c6fd115518de45688a28c330e3422545fd8ace3dea2e2c56312d9170e399839b02120af22e0c38d0b7f0e9c22545bd86f63f9a2dccac7161e1f1c58645b784f6061440045b1883a20f432344a38aca1e2c3c287af069e3eba133c313062e2eea079c041175e03ca0fbc26d04cd063e30f81851e36063c0fb81e70e12008a117c36d0f360e5c18b822f094514261d183810ade1422264ce8f09923a1a29fc53f01c6039c595453f963603945df42a7854e1c0c0c0400d801a14fa284c00d126d13a6006897c89cf00344bf44db801a2602152c00d054911d6006892c88e300344174469801a2262225c00d11c106c600681b08177003405d440f801a1aaa202c00d17c90f0e006869a8007003400143b9801a13a21a5c00d0cc90bfe00684da85d3003432d42e1801a1fc2083c00d020d0b3600682e8845700343254219801a11c20bcc00d08e905de00683c282eb003431b4173801a1712074c00d0b81031e00685bc816700342db40a9801a139a053c00d0a1101be0068468808f00342254023801a103a00fc00d0045006e17f87ae802b046c0938e78801b0b340b380e900de05dc0b9800d12ce0e2c10885fd02ba1a9a006c0e900de003400a815d04550056497801b014e0054006401b81d201bc006817302ee3c6c33b801b066605d43b680a8803705dc074806f1e62006c380889a801b03a4037817502e6007c059800d008e074a006c0e900de007c00680b381d216fc2d8838901462242006c0e9001a011e431892f076224d200fc0e900de05dc0238f31077100360bc80e90b7216c40ba817303aa18cc205800d008e1a0a006c1790b7216c4074817502e6075431983df00de16fc0bb80b3001a26443408842801b16c42e1872701d201bc0f7800d003e10940518835069502ce0bc85b90b6203a40ba817303aa18cc1ef821900de07bc2df81770b863c6c44d868102921094431892f120e02cc30c80c71c2d05e6074806f0b7e16c40bb801f02f205cc053873f0d5a101210cc0e900de16fc2d8817502ee007c0bc817304320b8448a80a70e7e10143b686ad9e36226c798871b0d5a1a022fec849125d0b860b3821901d21d2a10cc219059b03a4037837d19b6192400282e08433)) (q (ReplayFast.packedGroup 6 0x6b42d785870f7a247c0a680a8830700140c18c9689b3262c05a87c515ed07c60be874d09b212442c4827d0b0e3e6c4be81610ce206240a681f093272ae43e28aba93232a3c3e28a9093172a3c05a8af489b305f440a874d0b0e3e6c4be86710b121364311818902c20594491c68b0bcd226652e87c514bd0ece57a8aed155e28e418a8a9a840b065c1d99091040a226245dcc6311751d362c481610b1205f426c837d04f22cc409c837d0b0e0e8c3de87bf0ea21d3424c8922930333440ca8cb092ff025c0a490ae9247053449141718742078c1be8f9306c61ff4199837d04de2cc41d08c6304a902a6199826f03c60df43778c6317c616bc10b81ad015205c24bec69512f11d363de874d0f7d25ee311802285630df415883ba92f30e8c26d42a3873e3e020d8c8ab179502861518d0e810b078c05081e30cfa06741dc8bf10109069e1378455034e06c20c1c649030525de29a903a92471b8c4914241830a09047984975892225dc4ba807492ef00f425d492392461a8a4bac06120c125ce76184e292e314dc29a84e29233076c48c81d292db06240eb496798ae008a2f2c7970bca1e624b1c7c9175925866498c8f0252049c6a8495f8b522d9a3cacf8b18c61e524aec13b1ee125264a4907492b30ce4634473d9ca23b8c08c8e7c8bcb179439e49558a6e138210bc2170bc608424a8cc0506c51eee31187ba8a07140c2c7494b97421f145cf47e18cee1f824a3c28501c6311212ec33704b904ce20c80b5026525064a087d30faa1f3461d494192821f3c3e48c0c928330243e28c0a927f2f4c5e883c1179d24ee2c390b8926f1c6431087989243406c7d9489f88ea2482285c50b0922161c44f49198bbe18ca482cfdf12322bfa04dc13b12090216042809b003d00ae0158a3b01c62a7249ac93508ce117c573493595e611b456f492f8af615e4529492d94fe1ea4560492383ce085a48fc1e312e91e0e19189928e9b1d3448f82970f0611d248fc5a90b5a16ac14b8fba84cf248c133891f17b124ae01987be9247099c49149278f9a30aa492c57b16b9248e191831d176d247e1908bb4923b2b8422f8aec92332c5437f8aa4922b293452e89078f8e297a47bc4fb0a062bfa133c31b04cd0216042801e8b5f078c1368210857f1e3c15f8796810b16bc042409d83c609b404e48e1807a07ea00cc0190932409a0c3c00901ee07ea04ec389030d025e04b809c91af28fc3e78a4091ab235458a87cf162523563e487c51621233e52e87cf14b522f645e8b730f9e2dc245ec7c90f8a2dba45dc5af06c522de17f814e913b004c00380f68d23041c34c823c819b1cc4455401b8ae60e8409c838103c61ff461f801b019a1a42033c57300cd1a4609c8c1d187d08162b98139070242b41e285e10cd20814348801b056e1caa1ecc27907b1226e6f884ab1b59226610581fa86a71a741a990b90a6a053c3a0873b05f205cc59a45f798ca041a17cc10719f1027604e801e80cf22441d4838d02721fd417c83c521221c1438881af077217dc3978067052e337c0fd42f9871a0f1459c80030e0a0be2448cc6508d2310c17cc3b90e8233e212bc2f904ad21de39d83b890e7039c09648498cf619a401147c18d1e1f02421c969020d0be617c86ef124920f62d688bc8fbf25247fb47dd8fc622da3ddc27b1869037e1cb83170202054c40f881d1e3a211c42f887101bd172e18b85ca853711f414d41a983520432177c273065a2cc41a882ee8e0f160422346d58a32233a30ac37d108517c62ab86ff189113e613e889c88ff11f430a44478736040418cc0e519f50c362b18477053714647bd427584e225ea129c3990c8d08d6199889c845f17ac383420182022fa20fcc6d5212105962b98876801b00340b28b0704a62c144b78a890402096414d8ac50f8e0e5413a8b0914e20da40fc8235147907e614d8ac504ea29c41b48165160e1f1c584800d04a62c144b78a89072a080412c8585045e0d3c1c3883b0f7a2a7c0fc86990d2a0c7c41383af172a2be214dc00d04a62c144b78a89040209647cf827d0d1a2bbc53888b514ad094e0b28b07001a1f0c3e88b0900de2b12100c00d040229c413a8ac502ba094c51e427582ca2c1c00687c70fa22c248378b0484a70804538800d074601bc1be8b090776157c52b8aef0f52206c407841d06662a7a100c165160e00341008a3d02ba2b143e3839506d2096c5848235871a295c2df8ab306320a6a100c165160e00341ba8201158a1f1c3e8839504b62c24582822f070e20ec54f86990d2a0c7c18683af15c621cc339880f104e2122117c00d02ca2c1c3e38b090aca1f4458287dd0f622b8c324827484030594583800d1f3e01bc3468b0915de17c454f86fb14ae157c0f087a9046a206c4078903028a31220b2c165158a080411784f9088d08be0068253040211fc0b282810eda2c245448a7103c22b1412c88191566295c11780b515dd1db684881750d9611e63a082d28403295c006847f151208045388165158a13e45848aef0f3620645598479153e0c441428367072604dc3d48f1d10e20ebc08085b7903620743ed885f18a513e623f8a89001a094c2b388d5032e295c5828ae315de11362c0844c88ff094c0b28ac5001a161441e83a90c322c22100c165158a003440c8ab308f22a7c188828506ce094c1c9825b075e) (ReplayFast.packedGroup 6 0x13a42ba858f11863c740aa80b1074642441e285e1071a069c1ec8456834f04e40d3891f1f3a0b741af44579316055212bc0b1074642441e285e1071a04e455b8a8d00ce069c342863f0c76417412b823c85af011c254817d05ae115c3e48a5e88af296c16bc54f02820b5c23687c9001a13cc08182c1073a115c1bf8b751521115e3e487cf16290b5e2c4894d0282003408184f306fe153c160839d11aa2dd4546429d870223d43fb872f0a6a1c4416b90ac83db038c51740fb954e1f1455240bd86fa13e2023c58902ce0e8c0a0858909520dfc07d87f30fe215cc1e2867f03da1a740a78277008e180430486df049e094424081e90b463ffc05e81fb00be3e1c20941ed895215cc3f887f30b12050400684f3018207b414e823708e617ac0878a4b0d32041411e8e9f1c1a182473b84571f610a760f684a90cfe0504006854f00fe292c279857714ba29245238953050a0e642c788a9053907b6254867f0fe60504006854f020607b47da84731126117c48e8af5015a2aba0f6c1030cfe153c03f889308be2a6c08acaf50dee2aba03fd0910cda1fc43f9837f02720e8c15286990dd620bc0b982a303da002403f40fb89520dfc09c8141001a13cc2bb83a30c221d1c85c869d029e1c6429a873101f6113c1bf89a7061e09dc2a7851b0b1e230c463885b101604b406c815113063fdc08a82510be6254207dc4a906fe269c09c8719028200341d1844f04ee053c34e84f30aee153c0a0851b0b1e230c78e8155016223ec12885e90b7606ec07d474789520dfc3a3851111311d1e30884a906fe050400683a3089e1d1a449c4f30aee163c16088c3073a3c7465c474789e6153c28d82c1073a2642308c4a906fe050400683a3089e0454082810312a1146e22f8994830f0a9434c86eb081e05cc7c089d1030e07b211bc747046d0d16082810316790cae3a2872f0c220cac34a8699068a146c860487386fe0452131c71504c60cac336866102f223b2323c1050e66191a435c6ff18a11f5638d8a108f4f097c589479f8fe222dc33687b0837300cc351860703711d460828e9084a70414129471f864e3ab20b2c16502c11c663cf891e8d2304140818a4a88e70f1438f909102720dec26886530c7e11cc36582a48cff42442b98b430bc21a440ba4503820a140a2d2ca9506422b2a26ec6fd18a108be302822e8363039c26e41ad8d9642420a0c5a50362050485f81ac8af315e449241ad8b0e42e433f81ac87430e845fc45a5902a16940d88ae70f9e2ba2384cb610f9e2d8a2b5c56b21ca1eaa2d2c93b0281163637a87a68a070c4c43942df891621aa0d8c1410b1206c42c383a9217e24ec43687bd117a1a7c350840502c106c605481410b12161c1d490bf127621b43de869f0d4206c42c6840505bd06c60a0893b0b12161c1d487bd0e6242fc39c85030362162e1bd833312d5152e2c482730a5514b60b08277131114ae7c28b868a07251c0b044e79452023c52244738ae642440d785ea85bf11cc16f8b6f0fa62d2a239c7d50f9e2ff45c28931164d0b7e2bd873905be203478e8fad17ae1f4c5f542df8e720b7c2bd854f08e61f4c59783dd172d11ce65484730a050b7e2bd82df0f9e14aa16fc57b1186139c78e8b2705be2c8a295c8c31e3a3eb455b44e79186231478e880f1f5a0f745c1436582020e6c38c414182820d940be414182fa20540a08990895b0e0408a414182fa0504294854b0a4a153c2a8858b0b0e3e6c273868d16ca0f264648c26828305f40a0858707461ef43a88f9b0e7220545748aad0f9e1f145738aeb0d2a031c384840515322b8418a8a3686cb139c2b984a8828305f42c38f9b0d1a0e8c3de87510e7220544cb84e70e1215cc47b89990792235c49a808f06ca0f7457e8813102205040728893114e14b429584330b4a12b21e4c8150b0e1c2447b84e70ae602a406383b30af2117c1e4858f118a203c66449998e7202a453b8a6514de28ac3e7831514ea031c5314997932a0f2444c499595ee1f1457a497394861f14520486782020c6c47e45a58c921692432c865185a1f3c61548658f921f14614420386ee19543cd83dd011e2034409886510ce210410141b18af625cc4ca87cf03622fb24cacbcd11562fba4b9c57b0f921f145f588ab179125465a387c516910f262bd83c8928f15cc27345a58dea1692322c645084525064b984e089870c84261493d981e28b2322c64506c5249e3ea89268037006c0fd418f866e063a299c79b0a650d4e1b8894680cf0d4c03346918b661a422dec39f0b7916364a0858c91c302a400641f783c607da3d6c77b12791d361888d2089bb13cc26e4405871a101233fc7d30faa30a2063c7f1070e17ac06385370f5a19b40b984750cfd1c660718cfa8bd70e1c06387ae88e711cc5fa845f17f511ce233846d17e507960f281e7084511563e987d5176105062a7814085630ac45cf43a18f922fd20a0c08f02810ac63e78b9c83e30e1c38f87ac835b2fd43e78bf68173089405c419190fe1c6401140438322011402181fa807700ec470407f81ee01fc0fd417183aa11cc0ed40a983e224ec0be81f101522e8c0cb88d4815307c449d873902fa07c40548589006205c2054c17d03e216240188ba304de0df41d081e31f3a115430380a9056217ac42488d4815311547ce826f06fa0e841dd81e312a2))) (q (q (ReplayFast.packedGroup 6 0x13cc17b400386120c2c1a881a300050b9e3088f6902b5059607486dd0dc21a540b242218942042409b836705ce0c44142822085ef04141ec42e18d321b7a16ec86d0d3e136a160c6c3058908ee1bd823a857b160446442b991be115a158c81906550a9e2ac8886852f41bc2a742498aae21aa116c35505b9035606a8296810b09240424221873216da09dc53512a9006609d8018840b0b843dc4035806a0a9a0dcc285069a12820d5c547084105060568aa88257260c0fd400f8532003c2c4858b02cd03b61f18ce48063146c0ad400f82fa06e4007858905ed003e0be81b90562050422a820507461e74262810f04420ae419a837b0b1200c40b080ed0e3603bc16581c30f22030400740ed87de0e8c3ce8103066a13cc1bd85770182003c11e8d190d1a1a14076845b12ed03b61ce82c10a5223242a0400f81da15c41ce82bb103a202c08184f30e620af424585270582116c2318631025602640a48735020e107c2a487b5001e1ffc0d586390829003e0078e0d1cee08b474f400f8efa18e400781c100d504ae2b8815101b204ac0368410846f245c6b042058442297c3e48a5a837305f411b851d00fe3ed432981b909520814239423782fa08dc28ec45511a908de0a084c5021e05f411b85891f6a147403f8141020613cc15880c11c1a02d42a887cf15e908de11b8455117908de2b78237008f011c384456f99ba233a17bc37b06560bda0dcc3a306f615bc16e90ad037218fc11e465d884a011a0a0c1410019142633786e0828305f422a81410b0e142440a88d48b9f18b43cc445586f611522c7c0b515ed064643f874305ca0ef434a8191004618843c741458f52206c40781451169154605a8af28a8315442a68c2e89f72214576446794ce221456043ed94b6119c52942f78ee223d41f6823b0a820bda158c2b114f50d1e246810309f615342bd813708ce163c16088c3118a0d1c78e886908a7114c0aa407f99ba01fa158c17d0562173c32e87c9151919761108a908b43049c0908cfa86571ce419542b18562168403f8cdd132108d612c82348b432a343e78a8e88ab0ccc45242b18b42115415845a1846e19744a587d30b410a5e3788296807f075401f8c6c8b7b0ccc164418b831632ca0dcc1b90c8616f22d0c7cd1765088e38d80ef0b41088638a83c50951054e09b81010b6e054c111822110b91a1663a8f3e8b930e5c2e442698d3a09a20adc39d02b519fe37185a91e7d19e67d086af0e59192e2f090c50d1114ee302802285bb14ec2a082dd21d10a7600380f0814f1fc414e80a687a3038c09683d103d90dd61ba90aa82c712440b143d187a2201a2d9c109100a1282249cfad1156345c40d875d09251336080831b0f11124e42a8352881f103c24986670cf21c2c1dc82a4881f133424988270e3a1a8415242f98d3e1a8420741eb87522ce417c800306a216cc1dc81eb004516ce3828f8e85f316cc35082f88c7f199c33c82fe8bd713c468f447190e214bc64d42dd88e21ef2021c38d0ae64264021417388321732053c7f1104e029c33685eb02e505b60b687a8818f1c4c06341f18fe20b74809875303e1184605a87c08bef0ea4448853520f21ef434f85f68ad712442b5460186f21bfc4e287ed11c917ce1c587ab0cd2103a2f5c2ff1d51175e24684ef0c9517362be90ba89af1efc3de8fa10c0a00cc3ab84d721bd15e61c3844a8a9f0f1c032870502e6186c330866d1a360ce413f8a130ad218243b1859b12b1080e0f082028a630d343d444bd8ac212f2174c3a702261efc174874f0ea61a544bd86e08a37208c29944f985fe044a242c649206912062d18fd688f31c340b9446d8d3211e222bc7250d4d10764be90a887a71574328808f07ba40c444443c9871619ec2ee87b2874304e41c4891e85af1d0c16942b9846e011c1e4841d05ae13cc1d0886508ae0ae478e88c30af624d44c0858e8793011c11b83a10952219422b837f02821cbc2bc868d001a24d4279810307922dd41e943c9873a0b0429485510791115e5b087c916c9061e848866d0fe615cc3f8838d02720e9c16e879f030d08de03f817c82cb1884011407f8952011c0a08589001a13cc22b87f102ca15cc33f807f021e0e5423682370bd61a6411e8e9f0c12180473b8e9b07ca1734478827f1cf911b65288aad15d21bdc54c407f88e601fa22bc04709520dfc1d1844f08ad0e8649383a088bf040c0f6445795d21f14575441d97be1f245f043d9862607b21e9c963175507b60f6841c83fb07f420e43d18a4e1fba153c5d7054d0e560828103167d0b763f885eb053b16a414e423b864e1d145c3872f0476190c0dc42d78282003203fc573071a1e7c03f41f18e9e0bfc0b981f0856f0adc58e80e716590ade07180e517810a7634c82a484af0f441e987dc83fb038c1908a2e834f0c741b383ae82db3c7c068c369072a07f2058c48b0579011e02384a905ae05f40a0800d09e624d42c4848521220f142f080b114b605b4342863b047a034414e82cf0efa1d44525416d87460f64068c7cf14b902c60a0800d09e6153c2b984e90aea24d42c788c71016231444788c3115a3c742c48485074642441e285e10c920e3409c810305820e741cd815504ae1f3c05886850c7e18ec1b1823d0e6213542988433010e07ec06c82b7025603441f3816d1d2902c600684f30ae6) (ReplayFast.packedGroup 6 0x13f457980c1016a38ba29ec5110a52057c7b783850a5a2adc29e80ef0e36145425f453d8a22346c5898afd001a15fc09b8529159233ac40d848d128a105c1cb887d0e6213c41b683170b92234406c858506be0a34635833720ed14d60ae8a3e8a5b144440c83a7162215e458985290f8e2b22294c58b151a149e52d85110b0a3e6c34683a306f60ccc1dd825904f229d445a8af28a433eb42c08af289d30cdc3cb43f187e23bb226cc7cb0fa23092263c4f1098d11c608080cd08e21d32263c31d01ce2342237c0d506c500ce13981a304e600cc0378a90806700cc13c827314c100ce23787c304f209fc139815d098e158432787a11f3e0e8c7d785850cfe00cc01790df092200342c28a85148e28b454785810672145447a8a7d059e0e6c0848e8b1d3a049c67d44c784e611bc3e1815d0b0a2a1c5428a47145a2a3c2c088f5088e29f2260c5a9121911be139827f151910a67498ef30232397211bce651d46046477e41298b36049609282370252049c6a541259aba3a1c0928e3c8627040c0828b4485f311ec37042ad8086075a114c4ed0a36136411481b9055a12a40ca84f30ae613a44a38575001a13c421442ad89da1bdc17c422989b2146c27683a30966160415685f504510ab625488ab0dee1cc412ac255001908a628884ed0a36136411484f30f420a141cd84b30b0211bc48082ad01b23eb4455881b0e62346429e84c10626148432785f90969130628887c309521e6c276813709b20dfc2ad85090bf212d46268b7503450c4e2b680d918921bd426042ad8a221f0c2548815001a11bc429880709da160411484f3062604041b98285026e0ab437a812d1f5a22ac27584c710461cc42998d190a1214f4488446f89da160464d422986260dcc3cd82850aae039c37f82ad10a6216442d886f0ff2431c398800d045214443e18815095108a60808f1d1f5a08a42ba846f0345148628881b90c9a142228ec73900190c662bf81030631000e0018692812b000c04a451b80062ad2288c003161514260018ae489f7000c3ec44f380062bea276c00314b113660018aa0896b000c53944b380062bc2254c003161911ce0018ad688d30cc43cb44638e620d7a22bc513097d068613681a10e06300c229838906fa057a0fbc6711871068622b83a50712078c09c8f8104da300c0fb83b91fee06244c785db0341115e3ef81f688a7078c6198f38889f0c841e842e78b020b9a20ac4ff10cd0fb62ed84de868f0d1c1af436f8aca11a21afc3a91f5d0d1e43b90b48363000c0be81b1161d0c463d38a9084d3000c2dc423184da2c620dcc003161d06c600187cb1615068e0018a8a82fb000c563415980062bec561806f1601053e139832d15a904561308a6e81f70d14006407fa0c627aa018ca39016a28b2001c00302f9003e09b80308007003c03f8003149101fe00180fb00fe2a8c3e78aa5032a2a7440a800d068e2a6a07dc07f00062a8c3e48aa680ff003c03f84a906fe0e8c227800301f50436301830a819b0c4420a40a999ce41d2023c58f1521000e001817c80371a7c1a588430f25000e00d83ef003612a41bf8b75003612a402387c9102a00340548299019a06541e280430dea000c0868a5507da06c2086c10d14de0d1c536410d8aee0454276834708522aba001d09106fe20541d18c5d065e1cbc3a286eb0eee320411c800303b20184086411589f62a1a066ca5f14f201f6548888515ed011e00d83ef008e006c29080a9147e011c00d8815001a01f40d18ab680fb152c00d4047815229d454681e114b60e741b7801b102a00342c4807d0576206c39b8047032a0f1457e86f511cd011e40a800d14b60e7415d881f108e206c09b83a316261e6c02387db156e0cbc39787450a561a3412c823080fb02a45468a5b0036205400686590fae28fa023c1370371006e0be815904d2065c1d180a9053212a41e290910cf6053c02380cd04de078c1d0801b06be01f2066c15904d2053c054819711c2114c06681151622113457444538152115a0a7c269029e12a217cc947001909a60ac83810152233c2bd84b511ae251c006826908a6115c55c84b3085222ac57f873105f208f2229c947001a02a4259846316222bd41a3865d08a62bfa231c0a90f9e1974081832115ce103c57e854d09ba039c3934269928e003405484b304d2118c22b426984d22a3a231c3c52122178405485890f9e2bcc546865d02060c843d4839d15ce31ec40e866701b2202c15281fb025e0f3411c859f00da104456c44578f9e1bdc55b4453881e2ba2134cb1114ee221457a4159815223520a7c279131102a60be807f0151033653e86f7151d02a60be8589015214b4066889902fa02a4497899108c60e740ac881b101e33bc4398972819b02a40be85890a560edc28840a982fa114c4c988990152053c49d8731001a318422b830f032609a2054c17d125e114c4c88993073222642318159103603041d180a908e600342c380cd0f7911ce1cc8137050a131437b8109021e29dc6438c4c88c713644c840a98732030414288e1015209f405e86f70212043c1878b151316321c1b981531c11114e2c4845302c1115e142839b0b65114e2fa817c884305b4547441586ce24ca1ecc6230a110d563a184e4869b1a5c2f2432b920217c2184c3790f3604d4445880d1e3a114c2e641a38aa6)) (q (ReplayFast.packedGroup 6 0x1f2c56d8b8f1a3642fc40c8b7903262e2a0fcc84b12de167c42583a9053e2b720c9c539155505e64258b3316b20a7c2bd41758cee0be20b4c105062e17aa095c5371f0502ae2738a5080771a94149835d0aca00ec055883b0f5d02ae352829306ba00ec055877f05a502ae352829306ba41bc68d80ab02d242441e2817503f21b4c2cd812b0f2d05a63d2815e8257182450940ab80761a94149835d0ec60a5c0af86a505261db41ae40939586140454a40439b3a132c6d1403b8d4a02ac1ae803b0c361b3c0ba8192807702ac10686a501560d743658c5d0cea05e413181690ae60e34021812b02ea024c303803a82f31a94055835d043e19b4330817908d1087e055820da122087c4b286e081570b8c365866d041a41bc05585170e0a195c14b8d1b055a057a055c0ab071a0e040af40ab81560b8c339906f1a36315414b815f0256423c67f40ab815615aa171c3c72122057a106c61b0d8e05d425240ab81561b1c3c381988157145c28a8519043e14f468d85650e221c143be878b05c606b436580f50f620d441a780ab001a149c0da83070aa220b421484d307e902ae2b286cb0f6206b483780ab1e2a0f542b4820d19ce41d40ec40ab8a7e03d483786b3015636c46d6842b159d0b8e10f87050e221e2c8378d1b05fa1b842b4803e843f1b2484886a5043e12941ae421f8d9242443688c5d02bd064e62e8168831311b42c288190ace05d47bd806903262b72034d0b90e860ef40c883550d9a1a54368806920361e3c7e081d7218606244b3419386da159c7bd846d0b0a42e440c8aab062e00340c986c905a61cec1158a69149e331c2e441938ace3dec22d826b0b0a42e440c8aab062e0e4c0068acf06da293c2e482bb0afe096440f862d0fd61b6c3468a811e46417c56841658b361e842c785852172143c0068819021e3f24275836d15560c5c1c98a4f0b920aec4688259103a036431688a11016217c09780c100da05943c283370f7a0d3c67f80dd0326075a0b2ce0b1d120254742406b80d61f2c03586a510322aac0b2850f001a041418b83ab021e2b7403384a3032e3d041408e7880d7206455581650a1e00340828317021e01ac56e861900ce128c46f80910a5e382a035c36d02ca143c006806b149d0596135821e80d720645558101062e159c09c83930b0a13142e482bb021e096440e880b10be16cc56c846d04d611ec31680c109d6059445088d1025e1cec06c806d0f7a0d3c67f84390a921ba424d87910e920cdc035819383260b8c1428a968b6709644b783471e4a028c0f18389042d167e3e58076843f163c067c5671ef604e440c85851a360f1486590910e0a120c21a843b0a9207ec067889d043e12722c7c0770b131f2c56e457b8f962d6a2bbc06f02bd042e20c82bc80d3161c034894101a6042a1a4c349006515c63e880768adf0dec38f439987220e4c1cc817d00661e7216ac2d50ecd15b64e287ed0be10d2644284b28107020c1b1412b871a0d2446f889d025500ee0e981d50076232a296cc1106a50d7603b816708aa08a6114816080ff01fc3d4424586ba0912294c6b11d490fd61fa852c872b040c0828b40848f14a41ca8bdc842b091c10a456b8c5617422acc78f039a1e4a00ac73d002a38ec0908e4e8aa70ccc162455187ca0f84785454f8d1603d401589051cb515361f38d7e88530f94214454b8f062b2c18b8ab887e70ca41f9453d8b06143c32d4535821e3f24092452f982a2e9c05a8b58879315941e4452d87c23a4a216cef5085a37a2294c39502022d7a25fc6810e4612fa288c51116de1f2c5b9452787c223e2290cb4b0f862d32288c7d10f8e2dc20adc0b520aa056a1b0c3610e9513fe1908c7a87a318dc3fd423586f608d21b9c84f0825079e2c2835903c6079c4958fae82a70414096c3d10a4a07b203bca5b025a144403b8b130f36054c006837315921f1c5888819156e14e4110873106be2a321b9c153001a040c2bf812d0a2205744948a3f0e6222ac55b8819162213dc22741538a22054c56485350e722adc080839b02a62b2403b8b13025a14442af85b10e6224a2105c491093203da0a9c1530e722ada0a9c12d063a0e5c03b8b1306e61e6c14287c7162242fc546815182a611c203bc20b02be13fc5888511071a148400685830a1e196c22d83c50e2201dc564812d10321a6c55b8151151913fe1c6812d04162b2418e839706ce14442938afd01ce13fc34d85bf0a5a2a3455b88fd08e20a1429781528a4f0e34290800d0a22141c1058ac9025a1a6c2df856b0f5617545468ab708b605462388151193d14861058ac9025a14442638ceb15fa20741a4885f162223342df8ab6841701bc28841518a2216140cb866915ce11d40998af2825b14a429e8b11154614442938a3f0ace05741c28ac9064614b43e38b130d364244390870d0b7e2a3457e8ab709fe02b4290800d103a3c744058871025a04bc06880d900da29d40a8820b041e212469182908a5b14440808ab70b7e152a293c5290a22161429e8b11154614b455b831b0cca2b240378f9b1252149c58986e7151a0de41dc88ff0e462bf2296c52d1545152e3e38b128a532a8c2a585291591152e2888aa30a822c4c29e87c7162115062b289088a7b2a8c2888819156e14f4288852915920c5c28790bf0e862a3419b84e90f2618c438d8ad915fa) (ReplayFast.packedGroup 6 0x68c2c3850f0386159c2ce881905ca0a6c0344229834642fc16b850f02761d0c11480210c621e3c28586788453068c2c3850f0386159c2ce83df0905087e03b8a950f962a9a0e1c81502bd04ee09d800283233b8477386b71dc904ee2c387430a1e064409d859c83231d0c28781c3057e064431882d7217a0d3c1ab90bf0b0e143c24185630d5e21fc19b84e90c3e1e4c11c80230e361904222809b130e17ea0e1d0bd069e0d5c2878191217e0b5c40a874303860cdc27482c50472063c0e48c6b12c1070e19b84e903860b120f6c0e3073604040f68525092507b6190852d03da1d742d842158c8a15220eec0cb0c62077419c815d135e1f540c641dd8a32104a092c38502bd047e08f81dd024908362d2831d06462a920ffcae906462afa0fcc98b14b9046e6fe811b1c15047e092898d0236047c6a9415782ae00820f5c46b004107a60f486c10d7e3b820f4cef30d8a3b920efcb4b020630020eec119024204746ab41b995460c8418e8c08836310bc657418983121b0429441899d061aa473f4187879a00820bec3a5049e09440f48ebd048905ee27b84c282c30aa410940e998b603a20abc3e10a990556216842b1bc905462088527004103b6076802080d70f040104003800601ac0a88155095205f40ab81f10ae1055e0a8826902ab01ac0b0800302a21fd415881b082a30584276806b00060c9c1c2813909a2077c0a881b9106e07c42598259006622fc03b415182a212a40c3806a82a305840358003070a04e426882b10475000e0a8851b02aa1cc400184a904d21ccc1d182548007059c28d81550e6213b41cd806b07460cd440a823d1a321e74001810f0d1a15d412c803302ae12cc121881f016a211c70582db046505560a881b90a3601ac0b081890732068c006810502ce0e8c19a84ed0f3a05542bf815710fa00cc03b881b09e620fc077871b059605ec0c281ff0969068e40a8166831305440dc806b095209a40c3c7c308aa01da0aac16702c201ac1c289a70966043c00184ed0a3601ac0d180c1016a382c18b845502f905460b0851b00d61fd425481511f6a251c27684f3015a00320a8c06b02c21fd4254835d0fa205f2035c06b02cd04c61428397063a0d9c0a8406b80d601dc114887302c101ae03584a9045205841bf81390d4a04c43e181b90ae62d0c8488ed30bc216d415282ff0e561a8c151832d042904c625981310a1211840b0822909da1ce40068103207200cc4c44131896601ac254822909da1f0c0dc8197081e12d444281a280d701ac13c852b045101ae035822902c20dfc25a8b8700ee0d24276406b82c21cfc114402180d611cc0378020819b038c27f40218262033451a802113d62b72010ca9708e601bc5278155019a28d4098802105e22b4a010c13108e6033451a8c1b111603940108341067a2e3c0c38aab12521cc443e8c21102a2b6c20a8581182d061e3568ba90ca6096413e8c23117e305a0aac18702aa194c193828b06f604c40668a351106069416a80d915b6197c2b788f30e1e06240c286b28313033451a8131034a021c23985851f3e05dc1dc81c304860f542cd89b718e105560668a350262055406c8883030f3ed456e415588e601bc7cf815515b6061c67e872312fa064c56e418792520dec81f870f051e16f20aac5610e360cd43b3851511a61e6416581c90a6904c6239806f030e2b6c0988add0f8606244068f1d15ba07740aa8ad083bb1ce45558fad0b022b420aac18715b611cc0aa896f03271f0c03b4155901a3c743d48ba5136e05520c4c1891675061e239880d1e3a061c0c98a4e831311545ac4187902a0032098c80d1e3a11cc0c38131031200340c9c4a10325062609884731022229c0c48b5b030e2d5c1248b550a2a203442d89291f3e20643988aab04a62cdc19c801a83272064555418980de11ca098c18708e620444058adb026201bc0c44131830e04c40668a350abe1f0c60f832109ee117c5ac4189819a28d461084f70986040c5ad4187819a28d440888570e722aac40a8adb06a611cc37a86fb00ca2b72098c1870e7200340c384730326033451a80e30312061c1b888110fd2215c40584730df60c8427b82af026224a40bd806d0e621de4305827f065a07720c9c81915b506260c384ad101a3c742398b5b12de305c3d48ba8830f2aac239880d10b624a439887f9149d059633e83b880d701ac55e40cd88e601ac0ae8abc80d70594352884b0fa22b6c40c8aab0312346c54b818702ca01ac7a080cd10ea202c42584eb0a2a143c5698503001906262c48164830f033c2bb416582ca2b6c191806b1502293c0c48187152e0d9c23885c90a3a2aaa0c3c84b02ca199451a8077149e2b6c0c98add1f6a0ae40c38ad3001a02b4555419382ca07aa0c4c06b1502212c03b816515b6096c534906f0f8e2b720b2c86300ee00ec56e884b02ca06220bcc58505d101ae035884b12de05e40f78f2503260e5c1b481f9001a083455585cb09410836425881903d507e603590bf03d71f1c56d406b83f207ac1d4884b10c6186403584d883f3212c4b783a90756308c30c815e83d7212c4b7807703d60ea40bc884b159e2b7430c8a3507a62b420f5c84b12de167a0c9c3a9109625bc0bc8b5916a61f443e58adb16b607ac30c8b5107a628d20bcc84b0b0a25bc1d487bd0e6205e40fc8b8d0fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x141c00c816300f6108c15580090e4603c2013c45508b6000c23d8f9f0d1a0a142b086c9074609fc0378585026e009c02382150f36157c04485810832042c15f8a7b14c20df405e8183061e27ac0b0880d05be0d82044c55f0ac20e8c13f858515362a141ce820314da0df405e8183061e0232013c45b000611ec7cf868d050a158436483a304fe01bc2c2802706fa02f40c1830f00fe15740448a9b150a02363eb816107820032044c55d0b021064085845914f6304c44b407f95be2a64541807f15d5009e22d800308f63e7c34682850ac21a5434c827f125201bc2c2802704120dc414b8adf150624e45758a6b057a0e740f0879b0abe0514044808d082e106c1f5800502c602ec1448287001a171c12b4297927a023c0858a6c850b28dc516810b1471085656f80b51505056e080815a83eb12bc1e241d38bfe1abc3194083810608520ddc64d00ed06de124834283331a2c4828198813709541248f06805b14543cc401f850a007c2ed86230c52000c04d81b7037a0d0c01683f4803f007c0de809b000506c61a79046803f000c2cd801e8333098c6c2401f8c52007c2ed85dd0c46189c0dd819907da1e8c0d88c3b0ed21dac0e641b18c52074c2ed85dd033206ec0db801f0c4e1aec3d181b10ed62c520e9c6230b52007c313862912321b5c04dc62300ee189c0e987c30f96026c56541d38bb617740cc86230c4e026c1f841bb84a606ea0e6c2631b0106ee1318d948363094c771409b803e177c31186291f3e1abc139896b03a612041ef404d87be25aa01bc561000500b635d8076803f18a413181b103760744311862904a6007c0168d6f07f2121a00fc879104a00dc0d881cd03a2177c2ed86290c4e16ac2e383c9009a00e4228818119c20f2c6c882991a7e127c44e80f5084e01041b9851f0a46159c00f8591013501360e883411acd00b631486230bba176c2ef81d1039a013402e80c307ae236410e86af1ad207340e885db0c461abc6cb81f508a220a447183c90d7600b2026c05d052e366401c840f019100de0e681bb03a2177c2ed85dd0c4618a41fe8037009a0a5c6b88d9901920174207c82501860f5c46c821d0d5e366a1fecd4f1a9a356402e80390192209406183d711b208743578d5a809b12ac01b81cd037607442ef86230b8e0f241e588791102030c3f3804d1ac601741eb88d9043a1abc6b443f98b3606c60e681bb03a20a142ef85db0c4618a405781b10686032441280c307f10f261e4800287f7098c1298d8687f30fe4314826287f335b41fc83d7043a1aba0e6c1cd03a20a1431483f5039a0744314834107c3094c1f043f180ee0fc458a43f795962a3c12f8076879310940dd81cd03a20a142ef85db0c4618a43138483015e0fdc0f781b3104a030c1e483f507f21abc4c781a106fa0e0c19d43f984c635b44878d8c87ef109424185db0bba0d0c0cc842512b50fd61318d7487e31f44566434384c6362a14bc2631ad50a162ed85dd0c52189c0018199050a0a5c57b82970f862bd2142c62300ed09a661887c717fd05ee0bd828504d2360a0bdcd7f05463bca066c1030afe13dc06680e3064205ec227834310121d6c62342e386460b8a1f1c3d51eae130441e841f07c6008a041c0830a910fb613182531b2106c601c80ae82ab10b40d88154845f08bc3de43eb826e14c21f3c2551de50f961e686e0857f15741ee9031057d0f8e2ed815087c3098c6bb42a984aa0aa21efc34f20fd0f3e15284fb1172236a10cc943043105f6196819b02f90f3623e8002878312441b040d381a6213a1dec3a503c6200a150c2a11cbd028e051815e87731bcc011439984a6095471b438184aa094c6f9437381020dca1bfc47904510dde27c8695002d0dce21b842286d31d94001435588ee000a1a9c12b094d0d260a489848683166c001433d80061f4403b906f064f1f1c57543098992132c2698efa860f057400142ff8df2211217cca87145a291c5428a910aae0c220d4c05519ce06a2174c7990f2e0ac436f42e78bda146436a847f0c760ac421f42e586f20ddc51542e386d2172216bc58500050afe047865508650ac6373853a8127000c15f800d05ae0afc00684ef0562127c1c68387012628ca16bc48d09de16fc55485c314990afe001873915520b6451982b90c3201dc52683a9020229fc15f8abf05ab0b9c56042bf800618641d48a7f149a0ae403b819708cd0ac637a86fd0df22a541148acc845f08bc3df42af8492094c78242ad84a63b32154c2531dd50a961ef861680430fec01042a387fa008214ec3f900410a5e232802085271174010428f8a0a0082142c3f7004109f627a802084d30fac010426387ce008212ac3e50041094e1f1802084930f840104245879e008211ec60d0041080e09a8202810b09b4042417984f605e2067c03b019d056e2c0815a801f1604007423b86f6154a116c6c707d907de13d81f68453150400141c386b608b20d1c579000504ee68d8002810b0ea4042401380260a72034c743102a04ec0d1850f05ae42fc85e8359038601a4135830d0a163e843578021019e1cb43c9878f0ab208e40e884cf00ee31ac11488510476193c1f8423b8f96299a114c0c1045208ce0238a5e845338ac27e8b0080d3068c0e18567217a0d3c85f82d70a1e20642c38069045242441aa80cf106a08e424c837280d3) (ReplayFast.packedGroup 6 0x3d4701806f03da0222037ca93099a2a72004c003007601fc2ae800900321d94006810f020613dc0fe80030eca158403f85851f3e0e8c4948695060a17a481f82b10dde1bb4037829308aa2a6a037ccbd1d2e020c3b583b51d090026001856104fe00ec09f807f0b0a3e7c1d189290d321a541828a530526106415f80a706fa060c00485e9207e02ec37781e506c50176001803b00fe2ae42c28f9f12de1a345478af508320174182829302b6297202ec03b15ea2bfc3838a5c80770334001803b0a2a06542b0805d00fe157409a8a4b15763e7c034802d001a2a4c2bf87d701c6050c53e881706962abc8398532807700ec03b805d000601fc04580cd15622a4c300806f1575022e00188190276000c02e8ab11576292c178880d115a24a40348731001a1a442bf87fa80770174001807f04fe02e401d808b0ca6036a01dc0b900ba01fc01d80cd01b701ac55840cd9032000a01dc0b904fe00ec02e80030a3218ac23f8649019a0cbc30a864b0f3103365588a930ada2aea05cc0030ac20a6c01d805d00fe033438b80db0172297c5298a4b08320a4c30a82bf148902e6001851504fe006431680b881b7000c3bf8928819b000c28a83390b9d022e13f83350a3224dc173405d80fe000c037805d0116033452f8a4920860fbc52240cd80fe157402e808b14aa01a400680030a2a292417b852d0b1a09f2045c069001a0e6c02e807f0aba33dc15d881b101e0f741f78a6280bb01a4006800312521cc403783ab00fe00b402e815914be0e6c43e405d8746000c3ce827f00ee0cd41bd8069001a24a4398875900ba2954178881310820fbc0198375148900b619a8f9f0b0a1c6c2ca802d0c622e4202ec3790f36041414c8135073615fc2508cfb1036207406c80e101b6203c481816f10be3d3c0d288e501161bd4164828313520bac2d084d5091e01743f288ef214901fe0018a51019a2a6403f8abf060e28dc2c2806f074624a4575810915d20cd440c80690f3a0b3c556800d048e0e6c2bf831919f62b8406c871b0b2a04a40e7802c8213000c03f8abf00de2bac1838a370f86057203fc109146e01fc03b8167021228dc03f8077019a2a6409d81d282132944001812f15d220640848aac825f033454c8003070a29440848aad0b7e0c9a066c145157e04bc5288003019a28dc0848aad074e1864193415d80fe01da0a2c00302ba28dc066c12f14a207b45568371019a1472097c12f15d605140bec06f000505165288abf025e2bac0be8ae9000620640348aad001a05146308463150504be5748a51000620640348aad001a15fc1b28a37025e057455f417d957e07fc18e813b153104be5288a370213000c2b3839302fa2bac0f0800d0212122440e83170f8e202c3e58ae900ee0a6c00c827d025e18b4036815083c305f4575806903c105f6001861907522a0c0a2800d057201a40be4145862e000c6758f1d10e20344535906f00ee097c2388a99067a051203fc2d914a2000c4b7815d00de28dc22a807e83c31f1c57441d38f962baa0bec07702cf1f445744161930a423a0a9c025003e0ea448581d30f7104c6001896f14fe054c561855709ba228c78e813082a70b5c0018305030e2b02098cc83149902e617e82e8814f037c5338a770172037c0af8a7701be299c00180a7001a0ae42b840df8006037c0378a7881bf29dc053800d0006037c537815d0e7228ac1728a65099a291206fc0a7001a29dc52280030eca00640c940a794ee029c53380df14de000c0ae806f14560bfc53c40df94ee029c533800301be01dc03787c314f1009600f802481bf000c2c28305030e29b2053ca77014e02e63e38a78814f029c5318a770fa23ed403b8a6f03e229940568a44814f058453c8a770006029c05c80df0b82299206fc3930c8d02e6430882119d62912053ca7709ee0c7c51580a714ca1ccc0a940a7945629dc3e385d714f229bc053857081132abc05a8a7c808f2bac521808f14f1006600c896f0d4a0d7400c896f0d3a059c13b817c8033000c00c80b902ba011c03482b90111011e06f80030b36006405c815d079a003413e8ac1150a0e5c6758f1d10e204c463b80d101b229b483783f304ba011a098c31706462abc40c8af481bf000c2cd8003003202e40ae83cd15822a1454d831d01be0034034873915ea0cec557828f1a1204c206fc31d06ce16142e4825b14da41bc57b879b0f8e088457a88f5155d02f6080828f18e502e6101839701721ae43d482bb03c102e6101801900060f3405c8187001a01a415c80bc8173080c00c800308f60f3405c80df0217061c00640df80d20ae41938ae8817302d440e885f0406000c00c815d0b0a0f3422d810b0266061c3468731001a005c03482b90a96085455d81010172037a10acf1d10e2207442f836d13fa1f1c11290a31571080e001801902ba161423d83cd08b624b453f8abf103a042c405868d030e005c0068aa900d204042a58acb051e098c09740198032057a0f0c00d0e7229f20b0c7c714ed051609d8ae881e329fc05eca8f011b1f1c54840899582011e57a80278f8e2bda00cc027000624a43988f9f0d1a01bc23d845b0032003417c839d10fa011a00cc45b000611ec7cf868d004e01bc034873908aa0062023cae102162bb200cc28500fe0ecc0858a87151e29ec18a8a7c801315842c2849112f2)) (q (ReplayFast.packedGroup 6 0x51479a8307068205640ae8055021e3ecc0a887870cbe05640a2810f060e057402a8fb3035209ac09f8b89068205140a881570f0e42dc03280af0d0e028417d801084d70d043168150835305640878307068209ac13f8b870c2a0d440d4825107aa05442a1841f059a186c15d426b82b2043c1a08b8902b20c1c0d4826b00ca1e1c0a84285859a0c2a010c28118d6008201dc49102ca00dc458816706aa050c4ba828501d900c601d803085bb059c0a6812e8573092415c42db8326297a16cc2d7045d06de12483e6802306dc1a083ec800f001c0089091032e0292169c5ff0bb6025c371410d8b52189c086412982521522165c5ff02190af6083820285771e1c31083b882632b2c566813115290abe12482ae8573095472e408d811a29fa157c2551e110a7612a8f0a817331ac14082a8804302e477580211af10a4e12a8e9a801701d40058187001a059c129cf6f025d01d6149807e80170eac0c3800d02ce0ac401681d10392073c13a80af04a604bc29b80f701f225c4047894900c23ee43d680750596028401c82af001639144158f770602406c1dd82d106fa0c94104829c84a7059c01b8974805b094c0164227844e2a12158c24907f50aae13e800c812f0b5c10c809684bf097c52342a384a63982150c25504a63be2050c0a1054100761ea801d00fd0a7e12a8e60806300c4514429d9be237ac3b78de4853701fc03b84611581067e0cf829780ee1f2c1f842898a220a1e2908b4e850b059c03784e0850717847ac407b892201ea13bc06f09c909d612982491de100b612482551e01000e016800284e33d54001426b87c6000a12ecd0d0005095e1bb800280f701ec00141dd83ba000a128cf570005093e7f58002849b12f4001424b89f2000a118c5c5000505d60ba800282f305e4001412b8256000a067c0cf000508b62ca800283cf079c00142258c32000a110c65b000508661a38002842b115c001421386de000a108c35f0005083e14f800284170c34001420385a6000a0ffc5bf000507f634d800283d73dec00141e58572000a0f1c3050005078685a800283b7183c00141d392de000a0e3c26b0005069649480028343112c001419f8baa000a032c0650005044e0898002833b0f1c0014199a0de000a059c0b300050646807800282f73e7c001416f9eba000a0b3c58300050596283800282bb1454001415b8a26000a0acc50f000505362868002828b1464001414388f6000a097c59d000504a62cc80028213165c00140f98ace000a07bc565000503562b1800281770b6c49f40b9853a0a8c6bb409d8b26000a04bc3a90049024600185630bfe08e478a86a2811f184c0014085811e28ca022cfaf000500f6001896f000600f40cd83890272247c06a804519fe42d4001858502990116001804502720e2448f83a90b0a1a6c01e819d04da066c0f1895d1fb6025c2298f8c808b000c09c8389123e161401e819b010a17e47ed8f8c807b04a418380450676024401e8145003e027408f8109021d02760018129071204e405c404581ee0274048803d02520c1c1c4804511d209b4001812907120c1c0a1803d0122027407b85670b061674022901b01f2094405d85f9028a08c45c840bb860e0e2482b820b1e7204bc229404583c6047c82b826d0422011405d40f981f223a42d180ba81f3000c23e827101f2078c4a1825104262e441a640f78252043c04e8091007a0e2409c811f000602e61af8fdb123d02760018091007a09b404e85f9017203dc4b6834681ef18c43168482817317f4001409d860e09b4048803d0712078c82b8211038e03b2048c0030b3600f40a18129060e0244133833b013a03dc05c80030a0e066205cc5f9071204e4087895700fe1c6405c40f780060cec13380f6813b000c094830701220cec1338143013a03de2868513001a034e345810f120a1a44746409d82520c1c048833b04ce09b401e81430712027413a819f123102760bd905700063ce411690b48123000c01e80910f0a0d7a048c14500061e041af403d800600f40948307013a09b404885190a1a101c289840b067607540a18129021e0c1c006838903c6034c07b83a912b9034e001833b04ce0e2467f820f0dc2034c73c81910625034e34589051d1a3bdc77f86bd06250246136809d03c60242065c2551d2500f6136838903c600f42d7891302b100f604e81e3007a02467eb8158807b07240e28091013a0c1c01e800d0252032c1c481e3027201c4069815987520932069c1e304963e4c1b188bb0f2a034a048c1e304a2024412740d384ce0c2201ec0030252032c2c180d3007a082c27140d384da000c1c48cff0ace244c2fc85830252032c0f1813904a20934418835712fe152424b800300e2034c0e28353111a250c24140d3800609441a9848317221eec10c40cb80060e2408780d3109e09b42c180cb1f2633fc0a682508177000c2c180bb023e418407b414584da076a094c1290287000c1c4869a827f02e403f40ed882603b2097c0030ace04e421a8402825304e40f183a507123e040d081651805043600f863282130ea416e40e38c3a0b82070c7230561036e13d83e48177126425340b983d601da045c06f021a18ca037c01f121501760c9800980ba002401d800312de03040378a4b14aa0c5422a8a4880df000c4b7837908aa04fc01589050d16) (ReplayFast.packedGroup 6 0x2c5c37b8b2081330b5c00c8257065a007c0db4091872a1122013c09102be237c0134091804e0244041819903a628e4560807f14da1aac5424091804e066404181d303ca2a145608a5314da003412d82e2804f020c0138ac0803b000400c80830122071c15881d1039e06f4147827509020264183804d1292007411c82268133020c1918ac081230064016408395ea01860ab8011003218b40164057827603d2022c2630492351201fc0190905008e13e804900c2061c2218e9a8033074c0118019007e0c1c526403f8032294c1e6802914ba241c5298023079a0794085402980d2042a011c01902be050c03f8a53083228a4011845b006200a41198009057e2e240534029828601fc514855d14a6106422d8199033a02ac2428cc8804703041e6834102be0e641d580ae801f1bf437d8c2e8003055c1e6800f0056011401480230676000432482d7002e1b2c00282570cda05e408981d3040e0572000c0450056055c1e6802900460cec317800f05ae095c0e980c1002e1b2c08982f30bc6075c00082f50bc219b40bc800d03c624140538131007e020c716403f992a07cc0818dbe80533dbc16e4023801e008c365820305ae005c022802b03c6055c2dd815f00521a2c006826703a6015a014c3c50b6a1012011c62f008a00ac00781d3079a030404881d5007e03742f181790052043c011800c8123074c16b83cd012205340958940812318bc1e686df03a6003404880b7082102460e980450056003c16b81e302ae095c33685e1041a015e06080eb0111011602b814d0056003c16b81e303a6055c00680450cde19dc33982570a96029c48a8091012b2bd42108aca812302346418f1d10e203440a08ac2808b015c0848044810707e43e38232808b020c00783cd04f6038c1158649000a06141c18057029a00ac16b8157008a0b64798863520ae1ba4650404585ae0d641b086ed0089020e02b814d001a074c31784eb0056003c16b81e302ae020c048884d0b4e02541018113008a1b2c46e839119420c3c06c81c4812b003c04180910b4e0b5c0f18157109a332c02b814d00561d5c194828b024a0b1a048c057029a00340e980c10c5e00ac1e68091034607c41c3815f01c60d5c087815103960b140a4802382ae0f34352854b0d22008a041c62f00ae05340078157079a178c041809101c607040a8408385ae095c66585a720021d5c101407186362f4c59e887d17a9016602c820116d9015e1e683da8057115418382d703c600ac16b81e3060e03d40e9800f02ae06940be828302f61b1c13f83cd120a03047338e531c06025472f400f8c5e003a014c3cd05ba10747b740239b723a1402b8e0a801f008c0c88029001e0f34011815500fd003e01183cd0dc205640a6800d04fe0b5c0f181d302ae152c08981910e6201fc106827100e2003c526832314b9003e24681030afe1fec459882319d62b3453f800f158101c657f83231585008e1e686e100960f34370827f01b61b64200802902b2053434c869505ae078c0ab80f92122415c0a58083004601c41e68410811324147194023813e02640a590910e92022401184110382179c160868a811316b424d82950496035a041c00d05ae20c466f8549214e127408986e90de20b2413380d280530f3437080292122012a014c083079a1b8413f86d903a6055c13d840113a2012c0a5802906760bb40894029879a1b84041815705ae078c36c8159029a003413d804b029609fc82b81d313a210040e581bf01821a9414c8329045e043c3db81db005207e43998089122900a608b80291a8603f46a341179bf2380407ec75f00b100a608b80291c22381c70785d30ebe03f20edc0c103b6381470981171a91076e0fc82330f8e2b0c0a0891482bb0ca41c782ec81070f343708159029a13ac13f82d703c6055c0df815d2122064404182570652248a075c1f904661f1c098408381f204e4187800d05ae0cec1c281db01b203ac15981c5072201148538082838b31dc48a415d879a012c3704159879a1b8413f82d704a5055e1e680110c5610320a2c26515ed03f622082a4815f1b3400c817b1499021603f808514cd02860b384e280f701ec12e8fb901d9025e0db876b055d02461bf827080ab0044110403582fa057a008c145049200443c681450682054402a82b90f160abc3c28759053a1b942558035038a02ba02ac011028a057419b80a080230d0400881450c5a01543c0801f012e0244101401182a205140ac801104d60192065c0e5057100460ac814500aa00440ae81b702320ae4050813b0196018c1a4800d07aa040c08280fd019a055c05d40fd81fa0a1434840cb828a06dc08c908f057102ee1898be702022daa02ac14505760d040658247059a0b7c02a87810022057431681bd027e0c2c74c80bb1ce90b7e02a83ad039e092473d42cd84923a12123c14502b205740068103048e2952065c341028a0aec0ac800d0492032c081815d14aa05140ac824780d60334123415782ae0d1215dc159019a043a135c0cd105906a608281578f962d22050c89d211d0046008834102ae054202ac24904c6357a008c14502ba0284183816100aa0efc0e4801080ab01540abc781034901560a2815d060e05841a0805481430c1c0a281cf02ba0584008c0110682051415c81b70232019612480ca80ab00ac15c401182b2))) (q (q (ReplayFast.packedGroup 6 0x32a00dc2d701f20064097401581ca31f2001c339019a023c03482d70022008c118801b002a03041168019032a00dc06681a512d205ec1d1873b020e05dc31880030c861e6403f8049006201dc11980830c9a0edc017846f21bd00c616b80370072321425890de804701a400880cd001a09f40188187072a008a018c2d7002a00441168019003d006e00a8011003605ea00ac011011a1e5c167806905ae00440298231011a010c08f807319aa0c1c206801517c63fe411f849d010204a200ac3ef05ae014c0088043011a08c40ab8759075605f40bd800d00fe1a1c0188015079d00c60288431046d005616b80430022014c11880cd060e1b0400a869104e6090c018803480870b5c008808d0f2e1e640298231019a0c1c07a898501e60b0c2c58ffd1002076413c818d017e0b5c0ee8057002208c40ab830700d20034048804300fd0246183803080871a1c0218691008e06ec708408d8c62014e18380530c5a02340b08985019a3d8c0088069001a09f401181870121023604680cd011f01a4087408d8022047c034801e806b00d47064057860e065402b404d84e6066c026408b8972085424a89ae80fb01043cc40798022147a038cab902022972032ca4d016a29fa031c1f9016a023202ec06905550106020805380d2001a020c06906620744008800d021e1a4413e8022800b00140744027808233b4052401380c6005c0b387750eb2017401b81650922004c00e8231011e12e425d85dd08ea019409e835b0a8e43a40e1870100fe014c0134065892200dc0b3806521be05ea009c01700ba1d843ba81650ee63c4c3b58f11006e34740b184910e721d6425d8065060e05ec32080e100263d8c05040658e72099c077815e80bf1d6405b807680bb018c00b873902ce1dd43b587730eb20c6c1908065034a05f4183817b00be087403886af1eb201e409780d500b901e60a6801d055d01c60d283a302f60c1c0be873902ce01c403c405d9462017455d4079803a120c35780d51eb23c4469384d680e305343578f591e2210246ca811d02463a844908e6280bf017c3e18aa30b162e6202fc05f1771019600b87390f05018e00b87390eb2152c39c830f04fe17bc18d83211525017e2c58b9a802f017c00b806302fa0c6c03b87c31575018e19180170eb2099c03181a307223ed43b0807080c7017c191831b17b61f0c5eb4017802e018c1d3806500b308940af401780be018c1d381a305160b5c00b81130ea61d3c3ba876b0ec20c3c191805902be0a2c09c838501de1514268818b07e6198c4e840598eb20a2456687c304d230040ef848d0aae15fc26a8059115e2c9439b8385218e0364394406580be1d64191832103721f0c5de406380be01dc02f817d0642018c03287c314bd01960be875900ee1f0c5c4858b00fa037a031caa30f862a9a02fc001019501661e882a6807300d47068e2f023237fa01ac11b024e04846fc401f9e6a001c00f81d1006a003413e8007037a07240e7810f009239f47388e770492091401c85d91d2201644198f73019233840d98e9d1b7607bc21d8c5480b30f5c1f4821d12350126348800c806b0334045402d860e03b400e8069019e0334006810f04fa008c0818345035202ea011c2631ac1001e0038341001a09f400380ed1e6a012400c829f0526008c08c810502060a841968339076a0ec40d080348047001c0768f350526012414f802d04b200640af81030d22008c144838d03fd008e076875906620a843cb81190526008c1818170809300b40038019001a01240768fb904fa0a4c081908f04b20c1c03b8691149a097c13083bd14890126076908f0026057c11a802d805a0164076800d00ca070413e80ed03960a847dc825501da423c02f839900c601241568e9b1dba05ac2ec8039118220cc41c8f531ee606cc0c081ef0532227424f83cb084a315407f838100f21f8a032c00d00b203b4016827d039607040da82a104aa03b476682a31dba031408c88251d36030c7e0887b05a2044202cc341000d00b600383410551001e0658151005a3cd403280070022016404b800d02060a2416b8017074e083c640815e812f0164003813f005a004428f81511e6a2e24196806518aa06dc18380d1023205fc15c84b7012d0166016801102a220b403280bb00b21f4407d800d0022040c082817d0069001e006802d02a23cd403280cb0022041408180070a2200d4143830702f606943028b8901520f54240814f0dc500d605d80590f862d22003c02d02a20274008851f000e00d415a81fa800f065c83a8007015210e409c81f481a702a413d81748197032c00640d184aa37b2065c187001d02be1aa80ae816f1f0c1f840af81aa0b72055c01103d5027e13f8333048209fc1bd83bb06ae0efc47981c9200610f2005c00b001d026631882190d421a7c1e18969037e179a015c1890056020e04186bb0d823a8a041ce810d6a39fa015c2d701f200644af868709be18ec37181e707120e8410b8373007a415c25f828c804f0b5c26d84df005e437a00ec06f0596080a007c099004e00740418759003200ac0bd817d0a3e25f422a801f013e1a2c00782ae813f0064013801d0132020c3ac802b0a3e05ec4be830708aa007c07a8bc701962c7a04cc02708aa2a6c01381a50e6200641b48307003a056c00684eb01060c8404c8091025a) (ReplayFast.packedGroup 6 0xfdc2388ab8802f001c00d8af4802b005400b88628037002c003801300320e2c0fe40178016001c1c681fd003204ec00b40198002001403f807714ba1134547401780160f1437a838d03fe001403f84190aaa0044034800d021e13c42be8691198632fc02d826501ce292200ac00b000e294c57a813b00d22a6c263800c80270004002807f00ee29041e980a68017000403b87cb05ae00040038b1500162c041d5822d11ea01a455d800d07260c5c3328a4314be128478e887100260c441d781a71916088c10f401380020b5c1d588f500d20044087800d020a0c5c002807704220864398803f0c4a26a4015833f04b21722005c013000e001403f8b15002203340348abb001a043c52f84f1020a330c0a2400985ae0e2c248816501ee17cc41a8290800f00042b84005800200241d58005000e0d54105819e800f000400b800b002a01a4002800704ee00241d580210752057c1128296802f00540028007002e139200ac005002a000400f401580120eac002800b0029001e005800500120eac0038015803208440008014803303b4000806f0c4e086400acc6b05020f82003c001002a0064003826b00dd006600a801b0032001a00dc0cd129d006600082cb1f1220b200ac00100d2005400b801d0002002400580050756084405c4017800201dc004800b00d2029c1308005075601bc3aa82a90a96072c150401580020014034801500de03b200ac00100d2001410182cb01d9002e00080150016065c002800900ee00640668069001a005c01687cb14862c040298aba802f0064034800b000e0b5c034800d001603340cb80090c4e086400d81cf0392063c0d887bd0e62005a00dc6270cd6012415e401585ae000400a801b0016054a00ac01b0016005400483ab0082080c01a80490bfe0f0c20f80a3005d006e00a800b003201040184019800200241d58197052d0056000819700120eac14b80150e62065c00480cd00d2011438d80170019005600087310016065c002800900ee00540378043019a01a402081070432003433587cb002e2aec10d81cf00ba0c5c0e6401780020eac03b87cb043e0c443418aba802b0004005819700120eac0288296802700042cf400b85ae08c4002c001001201dc3e88001001200441d58077052e065c0538261000a0ea402c400980161ce416b800d0016004c0048ac10462061a004c0010016004c0668acb074e002400082d702b60094003401380021ce4006801509ee0c1c0d2817d073e000c03b832d1712006c009815b002e0dec145858b192206ac013816e8027000416b80770006003427b801b034a1cc47cd817d01aa08f401280190f86004c139803314be342c61b839d020602c42a4401b85ae0004118823d004a004c77c4017802e153a00cc2d700020d040018025002607a200ac00100062e24053832d0e7201dc52e8af5110a2a3c026804f05dd003e00081928017002c007800105ae01dc0be8015015e08c40ad800d0f86297c55d80ad160100560008003003a005400c894f01d900660008077047a000c00e817d0f860a3c52f8abb02023a6a00ac00109d6000c00e8077034a1cc4183817d000e018c3e1801314be2aec5808a430736040400a400f85ae000c1838a4102fa2c5455c8a5d00e22bd400785810462111c0ad8afe801f000c1838a41034a1cc40be8b150abe29741cd85b1154a2bd42c0844715fe061c006803b06d1002e0058acb041600a4560400b8002002c0068aa9149a02b437b8ac3152a3ed402f400b815e002c000806915960594004400b80d22b2c147800f0752002a007c2d7000201dc11e854b004a3be402f81a30675002e0008077159608f45608a7f018201943478e39059638da004cac30126017a002c00100ee029c52e8a8f11d62bd2000c001001e032c005800500ae1072002c019000a0da406540058036003c1838005160228ec01c8008803705f4007c15f0046006c036400b85ae09fc0af801b0032008c1109091035a1984336889f00f10016039804b00c2003c30e862300e6002c0848047000a107c03e400585ae006412786490009002e00c800a80c3127c00c80790017071c005404780d601fa007c073093e01ec0b0801905720b5c039807b010625240078075093e00640738085008e088403c801901a2031c10440478106039403980851456020403d8949001e01d424f80610032213404d80d100fe19540234085810201cc03d80831292127c0b08061033207dc3459021030a08ec0af40818106039c039807b1292127c0b0808104f60ffc03582b68103127c00c800f010601d4039807b1292058444d82090452027c0404083803201cc03d80d307aa19bc128863d00fa001a040c061008e05fc3e3808480fb25e40af407b80320542039c49f004601b616b80190442079403c406382ca01ea02bc01907b1014e1b5816880a3004403e40498d8e0b4a022c34b03c1010e311810c80730b5c000873904ae188c003403580221e4a018c0110f2d00be06a844480470b5c00d830701f2006409780110a3e00bc39c81d30a9603c4018800f01821ea40318023103a1f8440580a7012a05b455480bd00da0112018c307003601fc018806b158500c616b801b00fe03e400c812f002200c40358afe806301fc00d87c700d62c02017c3071229008e34582670676022200dc01b02ca)) (q (ReplayFast.packedGroup 4 0x1403f855b00ee1934003844d0a66222453f848d010e00f42a28ac2802b0b5c0058003000e001403f80550bee084c22d8ac114fe1d040998a4c802300040018007002229fc034800d019a001403f8077149a0d1416a401180020b5c002807f00ee000c0038acd0c9a28cc0058069001a00440f082191582189c00a8087002e114c1c18a9500362b0c01b822d008a00fc04580ec80371e6c2ae813502e60caa00bc26d001500560008069001a000c0038ac10afa001403f841905360de403b864d0f36157409a8011111239cc44a848b091a205c5618147008a0364126400b8006001c533800b14660004003800500fe01dc1e98ac08017000403480cd0006001c002807701f6043c005868700ce32041e2828104061dec0c4400b800203340348005021e001c00180fb001601fc03b8a670ca200340088e811d3a0a0402e84f103c20264561400b800201a406680030022001c002807704b231ac1d482191582189c00580f9044a02ac07d810f0055002e000800500fe01dc0038a6707a628ca003c3ab0016001c00a90cb02bd0056000800b000e04ec00a8a9d063a0d9c03b8069001a005c08a85c914a9005e000800700160054002807f00ee17dc5768a87089a2952003c001000e005457f800b07563ed45528a5d002e0e340fe81ff151e) (q (ReplayFast.packedGroup 3 0x3c2c58a9080170004003817d05b5002600380090002001c0d28731060e00140018a5d154a0064009858111560df413781e70ffa060c1768ab880130c1c0be800f14862a9c52f800903da003439c8aba801313dc002807f14862a9c52f855d0642117a003c0010006001c565805f00020b5c003800501ee024c561800b001a0024248815f0f5632040d782048017002c0038ac1000e28cc5268001000e024c5618fb5152a001403f807707a61bdc53380b31551002e003809315863ed454a8225149a0e9c37b8aa88007001c00180cd00d22aa4006800b002a2b340088a4d0afe3eb440d8823111e2b04000857f026e) (ReplayFast.packedGroup 1 0x40018005000e05f403b87c315ed000e0018af5000b001c0018009000a162c00c40058002001c004817d000a01fc03b800b089a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30846 : (runProg 6 (evenMask 217) (s30846,get4 s30846 0) p30846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h35 h64 h72 h76 h79 h80 h84 h98 h103 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s30846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1119,(R Z4632 u103 103),Z1119,Z1119⟩,⟨Z1837,Z5739,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7047,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1251 u72 72),(R (R Z4816 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6094,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2781,Z7338,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z518 12),Z3873,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1405,(R (R Z4887 u8 8) u72 72),Z1405,Z1405⟩,⟨(R u12 Z2260 12),Z6478,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2968,Z7797,Z2968,Z2968⟩⟩,⟨⟨(R Z907 u20 20),(R Z4248 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),Z5441,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),Z6832,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,Z4714,Z1151,Z1151⟩,⟨(R u109 Z1906 109),Z5777,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2665,Z7091,Z2665,Z2665⟩⟩,⟨⟨Z292,Z3694,Z292,Z292⟩,⟨Z1321,(R (R Z4833 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u34 Z2145 34),Z6162,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z2831 127),Z7380,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z3992 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1429 12),(R Z5130 u103 103),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2293 u76 76),Z6638,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2991⟩,⟨⟨(R u84 Z970 84),Z4364,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),Z5540,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6889,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R (R Z4765 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z1973 u98 98),Z5935,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2719 113),Z7181,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3756,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1351,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1351,Z1351⟩,⟨(R Z2187 u98 98),Z6266,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2858 64),Z7539,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6729,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 Z3030 127)⟩,⟨⟨(R u84 Z1027 84),Z4462,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u34 Z1723 34),Z5618,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2518 113),Z6946,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1216,(R (R Z4799 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2033,Z6018,Z2033,Z2033⟩,⟨Z2762,Z7272,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z470 12),Z3810,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1380,(R (R Z4869 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2236 u99 99),Z6379,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2892 u128 128),Z7635,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4138,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),(R Z5281 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6772,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u29 Z1044 29),Z4540,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 (R u34 Z1819 34) 35),Z5678,(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,⟨(R u113 Z2553 113),Z6979,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,Z4666,Z1133,Z1133⟩,⟨Z1863,Z5747,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7056,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z3649,Z255,Z255⟩,⟨(R u29 Z1261 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2082 u72 72),Z6113,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2785,Z7347,Z2785,Z2785⟩⟩,⟨⟨Z531,Z3877,Z531,Z531⟩,⟨Z1409,(R (R Z4892 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2270,Z6507,Z2270,Z2270⟩,⟨Z2976,Z7805,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z922 84),Z4318,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1534 93),Z5466,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6857,Z2435,Z2435⟩,Z3093⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1160,Z1160⟩,⟨(R u34 Z1931 34),Z5811,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u84 Z2670 84),Z7107,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3713,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1328,(R (R Z4838 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u34 Z2154 34),Z6186,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u64 Z2845 64),Z7490,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4000 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u84 Z1441 84),Z5148,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z6666,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩,⟨⟨Z988,(R Z4392 u103 103),Z988,Z988⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5549,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2506 113),Z6903,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3202⟩⟩,⟨⟨⟨Z88,Z3542,Z88,Z88⟩,⟨Z1193,(R (R (R Z4771 u8 8) u72 72) u79 79),Z1193,Z1193⟩,⟨(R u35 Z1978 35),Z5958,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2734,Z7209,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z4855 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u35 Z2197 35),Z6278,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2869,Z7543,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4028 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),(R Z5256 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6746,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3034⟩,⟨⟨(R u84 Z1031 84),Z4490,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5647,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2523 49),Z6953,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4803 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2041,Z6038,Z2041,Z2041⟩,⟨Z2769,Z7284,Z2769,Z2769⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1385,(R (R Z4873 u8 8) u72 72),Z1385,Z1385⟩,⟨(R Z2241 u99 99),Z6406,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2927 113),Z7662,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4194 u79 79),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5298 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6802,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3064 64)⟩,⟨⟨(R u93 Z1082 93),Z4548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z1823 35),Z5695,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2575,Z6987,Z2575,Z2575⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,Z4694,Z1142,Z1142⟩,⟨(R (R Z1867 u98 98) u99 99),Z5754,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R Z2650 u20 20),Z7063,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z268 u8 8),Z3674,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1292 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6122,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2803,Z7370,Z2803,Z2803⟩⟩,⟨⟨(R Z562 u76 76),Z3889,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,(R (R Z4898 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2276,Z6522,Z2276,Z2276⟩,⟨Z2983,Z7820,Z2983,Z2983⟩⟩,⟨⟨Z934,(R Z4338 u103 103),Z934,Z934⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨Z2466,Z6864,Z2466,Z2466⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1170,(R (R Z4756 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u34 Z1943 34),Z5847,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u84 Z2674 84),Z7122,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1335,(R (R Z4842 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2172,Z6214,Z2172,Z2172⟩,⟨(R u64 Z2849 64),Z7501,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4008 u8 8) u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u84 Z1448 84),(R Z5208 u79 79),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2306 45),Z6690,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2999⟩,⟨⟨(R u84 Z1019 84),Z4422,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1638 80),Z5581,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6912,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3550,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1197,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1197,Z1197⟩,⟨Z1987,Z5978,Z1987,Z1987⟩,⟨Z2750,Z7231,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1360,Z1360⟩,⟨(R u35 Z2207 35),Z6354,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z2876,Z7553,Z2876,Z2876⟩⟩,⟨⟨Z722,(R (R Z4034 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1485 93),(R Z5268 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6752,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u84 Z1035 84),Z4504,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u35 Z1782 35),Z5654,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6959,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3614,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1231,(R (R Z4807 u8 8) u72 72),Z1231,Z1231⟩,⟨(R Z2053 u8 8),Z6058,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2773,Z7313,Z2773,Z2773⟩⟩,⟨⟨(R Z506 u76 76),Z3854,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨(R u12 Z2246 12),Z6430,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2939 113),Z7705,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4206 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5308 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6815,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3069 64)⟩,⟨⟨Z1098,(R Z4560 u103 103),Z1098,Z1098⟩,⟨(R u35 Z1827 35),(R Z5709 u103 103),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u49 Z2579 49),Z7013,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨(R u45 Z1873 45),Z5770,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2654 u20 20),Z7084,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z282,Z3684,Z282,Z282⟩,⟨Z1307,(R (R Z4829 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6146,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2818 127),Z7375,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z3978 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1420,Z5093,Z1420,Z1420⟩,⟨Z2285,Z6614,Z2285,Z2285⟩,Z2987⟩,⟨⟨(R Z960 u20 20),Z4356,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1564 29),Z5528,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),Z6875,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3505,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1174,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1174,Z1174⟩,⟨Z1960,Z5866,Z1960,Z1960⟩,⟨(R u49 Z2687 49),Z7154,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3737,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1346,(R (R Z4846 u8 8) u72 72),Z1346,Z1346⟩,⟨(R Z2183 u98 98),Z6246,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2853,Z7509,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4013 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1457 84),(R (R Z5227 u79 79) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2315 109),Z6719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3023⟩,⟨⟨(R u84 Z1023 84),Z4442,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1649 80),Z5596,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2514 113),Z6921,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1201,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1201,Z1201⟩,⟨Z2001,Z6002,Z2001,Z2001⟩,⟨Z2756,Z7243,Z2756,Z2756⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨Z1368,(R (R Z4864 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2219,Z6371,Z2219,Z2219⟩,⟨(R Z2887 u128 128),Z7571,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4042 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5273 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6759,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3052⟩,⟨⟨(R u84 Z1039 84),Z4520,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5660,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6971,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1238 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2068,Z6081,Z2068,Z2068⟩,⟨Z2777,Z7332,Z2777,Z2777⟩⟩,⟨⟨Z510,Z3860,Z510,Z510⟩,⟨Z1401,(R (R Z4883 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2254,Z6462,Z2254,Z2254⟩,⟨Z2958,Z7712,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4228 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),Z5433,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),Z6823,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3076⟩,⟨⟨Z1110,Z4604,Z1110,Z1110⟩,⟨(R u34 Z1832 34),Z5723,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7037,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1120,(R Z4640 u103 103),Z1120,Z1120⟩,⟨Z1838,Z5743,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z7050,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z4817 u8 8) u72 72),Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z6102,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2782,Z7339,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z519 12),Z3874,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,(R (R Z4889 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u12 Z2261 12),Z6482,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2970,Z7798,Z2970,Z2970⟩⟩,⟨⟨Z908,Z4313,Z908,Z908⟩,⟨(R u93 Z1531 93),Z5451,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6833,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z4716,Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z5784,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2667 84),Z7092,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨Z1322,(R (R Z4834 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u34 Z2147 34),Z6170,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R Z2836 u103 103),Z7383,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z3994 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1432 12),Z5135,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2294 u76 76),Z6654,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2992⟩,⟨⟨(R u84 Z971 84),Z4384,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5543 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2492 49),Z6894,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R (R Z4766 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1974,Z5939,Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z7202,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3758,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1353,(R (R Z4852 u8 8) u72 72),Z1353,Z1353⟩,⟨(R Z2188 u98 98),Z6267,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2859,Z7540,Z2859,Z2859⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4022 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5253 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6732,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3031 127)⟩,⟨⟨(R u84 Z1028 84),Z4464,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5621,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2519 113),Z6948,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4800 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2035,Z6022,Z2035,Z2035⟩,⟨Z2763,Z7275,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z471 12),Z3813,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1381,(R (R Z4870 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2237 u99 99),Z6382,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2893,Z7636,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4142,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5282 u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2357 109),Z6793,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3060⟩,⟨⟨(R u93 Z1070 93),Z4542,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 (R u34 Z1820 34) 35),(R Z5681 u103 103),(R u35 (R u34 Z1820 34) 35),(R u35 (R u34 Z1820 34) 35)⟩,⟨(R u113 Z2555 113),Z6980,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,Z4668,Z1137,Z1137⟩,⟨Z1864,Z5748,Z1864,Z1864⟩,⟨Z2628,Z7057,Z2628,Z2628⟩⟩,⟨⟨Z256,Z3651,Z256,Z256⟩,⟨(R u93 Z1281 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨Z2786,Z7348,Z2786,Z2786⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3878,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1410,(R (R Z4894 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2271,Z6510,Z2271,Z2271⟩,⟨Z2978,Z7806,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z924 84),Z4332,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),Z5467,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2449 64),Z6858,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3094⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1165,(R (R Z4753 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u34 Z1936 34),Z5812,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2671,Z7111,Z2671,Z2671⟩⟩,⟨⟨(R Z297 u72 72),Z3715,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1329,(R (R Z4839 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u34 Z2156 34),Z6190,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2846,Z7493,Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4002 u8 8) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1443,Z5150,Z1443,Z1443⟩,⟨(R u45 Z2302 45),Z6674,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2996⟩,⟨⟨(R u84 Z1016 84),Z4408,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1606,Z5555,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6905,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1194,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1194,Z1194⟩,⟨(R u35 Z1982 35),Z5962,(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨Z2744,Z7210,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z4856 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u35 Z2198 35),Z6282,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2870,Z7544,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4030 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1479 29),(R Z5264 u79 79),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2329,Z6748,Z2329,Z2329⟩,Z3035⟩,⟨⟨(R u84 Z1032 84),Z4492,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5648,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2524 49),Z6954,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3594,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4804 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨Z2770,Z7307,Z2770,Z2770⟩⟩,⟨⟨Z491,Z3843,Z491,Z491⟩,⟨Z1386,(R (R Z4874 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z7667,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4196 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5299 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z6803,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u93 Z1083 93),Z4553,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u35 Z1824 35),Z5702,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2576 49),Z7009,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,Z4696,Z1143,Z1143⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z5762 u103 103),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R Z2651 u20 20),Z7066,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z269 u8 8),Z3675,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6126,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2810,Z7371,Z2810,Z2810⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3890,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1416 12),(R (R Z4899 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2279,Z6526,Z2279,Z2279⟩,⟨Z2984,Z7821,Z2984,Z2984⟩⟩,⟨⟨Z936,(R Z4340 u103 103),Z936,Z936⟩,⟨(R u29 Z1554 29),Z5478,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2468 80),Z6865,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3500,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1171,(R (R Z4757 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1948,Z5854,Z1948,Z1948⟩,⟨Z2675,Z7125,Z2675,Z2675⟩⟩,⟨⟨Z315,Z3724,Z315,Z315⟩,⟨Z1336,(R (R Z4843 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2174,Z6218,Z2174,Z2174⟩,⟨Z2850,Z7504,Z2850,Z2850⟩⟩,⟨⟨Z618,(R (R Z4009 u8 8) u72 72),Z618,Z618⟩,⟨(R u84 Z1450 84),(R Z5212 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2312 45),Z6713,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3009⟩,⟨⟨(R u84 Z1020 84),Z4430,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1640 80),Z5584,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z6918,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1198,(R (R (R (R Z4776 u8 8) u72 72) u79 79) u103 103),Z1198,Z1198⟩,⟨(R u35 Z1990 35),Z5982,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2753,Z7235,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R (R Z4861 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u35 Z2209 35),Z6358,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2878,Z7554,Z2878,Z2878⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4036 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6753,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u84 Z1036 84),Z4506,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u35 Z1783 35),Z5656,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u49 Z2529 49),Z6964,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3615,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1232 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2055 u8 8),Z6070,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2774,Z7314,Z2774,Z2774⟩⟩,⟨⟨(R Z507 u76 76),Z3855,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨(R u12 Z2249 12),Z6434,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2942 u125 125),Z7706,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4208 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5310 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6818,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z1107,Z4574,Z1107,Z1107⟩,⟨(R u35 Z1828 35),(R Z5717 u103 103),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u49 Z2586 49),Z7016,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,Z4704,Z1147,Z1147⟩,⟨(R u45 Z1885 45),Z5772,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2659,Z7087,Z2659,Z2659⟩⟩,⟨⟨Z283,Z3689,Z283,Z283⟩,⟨Z1310,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z6150,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z7377,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z3980 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1423 12),Z5117,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2290 u76 76),Z6622,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2988⟩,⟨⟨(R u84 Z967 84),Z4358,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1565 29),Z5530,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2479 80),Z6878,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1175,(R (R Z4761 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1966,Z5869,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z7176,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3738,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1347,(R (R Z4847 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2184 u98 98),Z6250,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2855 64),Z7514,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4014 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u76 76),(R Z5237 u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2317 109),Z6724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3026 127)⟩,⟨⟨(R u84 Z1024 84),Z4454,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1654 u128 128),Z5605,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z6925,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3572,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1203,(R (R (R Z4780 u8 8) u72 72) u79 79),Z1203,Z1203⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨Z2757,Z7245,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z460 12),Z3797,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,(R (R Z4865 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2221,Z6374,Z2221,Z2221⟩,⟨(R Z2888 u128 128),Z7607,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4044 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1491 93),(R Z5275 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6760,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u84 Z1040 84),Z4534,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5661,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2549 113),Z6975,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3317⟩⟩,⟨⟨⟨Z218,Z3633,Z218,Z218⟩,⟨(R u84 Z1240 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2070,Z6082,Z2070,Z2070⟩,⟨Z2778,Z7335,Z2778,Z2778⟩⟩,⟨⟨(R Z511 u76 76),Z3861,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1402,(R (R Z4884 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u12 Z2255 12),Z6466,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2959,Z7716,Z2959,Z2959⟩⟩,⟨⟨Z883,(R Z4232 u79 79),Z883,Z883⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6824,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3080⟩,⟨⟨Z1111,Z4608,Z1111,Z1111⟩,⟨(R u34 Z1833 34),(R Z5728 u103 103),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2590 49),Z7039,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3388,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1125,(R Z4644 u103 103),Z1125,Z1125⟩,⟨Z1861,Z5744,Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z7051,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3644,Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6106,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2783,Z7345,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z522 12),Z3875,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,(R (R Z4890 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u12 Z2262 12),Z6486,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2973,Z7800,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z920 84),Z4314,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1532 93),Z5461,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6836,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3088⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z1155,Z4722,Z1155,Z1155⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨Z2668,Z7093,Z2668,Z2668⟩⟩,⟨⟨(R Z294 u72 72),Z3708,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,(R (R Z4835 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u34 Z2150 34),Z6178,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2840,Z7384,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z3996 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1435 u20 20),Z5144,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2297 45),Z6658,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2993⟩,⟨⟨(R u84 Z972 84),Z4388,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6895,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,(R (R (R Z4769 u8 8) u72 72) u79 79),Z1186,Z1186⟩,⟨(R Z1975 u98 98),Z5947,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2726 113),Z7203,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3759,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,(R (R Z4853 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R u64 Z2860 64),Z7541,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4024 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5254 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6740,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3032 127)⟩,⟨⟨(R u84 Z1029 84),Z4472,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5623,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2521 113),Z6951,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4801 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2036,Z6030,Z2036,Z2036⟩,⟨Z2764,Z7278,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z472 12),Z3818,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1383,(R (R Z4871 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2239 u99 99),Z6386,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u49 Z2895 49),Z7637,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4162,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z1500,(R Z5283 u79 79),Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6798,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3061⟩,⟨⟨(R u93 Z1076 93),Z4544,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 (R u34 Z1821 34) 35),Z5693,(R u35 (R u34 Z1821 34) 35),(R u35 (R u34 Z1821 34) 35)⟩,⟨(R u113 Z2557 113),Z6984,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z4676,Z1138,Z1138⟩,⟨(R (R Z1865 u98 98) u99 99),Z5750,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2645,Z7061,Z2645,Z2645⟩⟩,⟨⟨Z264,Z3671,Z264,Z264⟩,⟨(R u93 Z1286 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6115,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z7350,Z2787,Z2787⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3879,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1411,(R (R Z4895 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2273,Z6514,Z2273,Z2273⟩,⟨Z2979,Z7808,Z2979,Z2979⟩⟩,⟨⟨Z926,Z4334,Z926,Z926⟩,⟨(R u93 Z1536 93),Z5469,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2452 64),Z6859,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3098⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3495,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1167,(R (R Z4754 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u34 Z1937 34),Z5814,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u84 Z2672 84),Z7115,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z298,Z3716,Z298,Z298⟩,⟨Z1330,(R (R Z4840 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2159,Z6206,Z2159,Z2159⟩,⟨Z2847,Z7494,Z2847,Z2847⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4004 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u84 Z1444 84),Z5158,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2303 45),Z6678,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2997⟩,⟨⟨(R u84 Z1017 84),Z4412,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1624 64),Z5557,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z6909,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1195,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1195,Z1195⟩,⟨(R u35 Z1983 35),Z5966,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2748,Z7212,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R (R Z4857 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u35 Z2203 35),Z6286,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2872,Z7546,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4032 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1483 29),(R Z5265 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6750,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u84 Z1033 84),Z4498,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u35 Z1770 35),Z5650,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6956,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R u84 Z1228 84),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨Z2771,Z7308,Z2771,Z2771⟩⟩,⟨⟨Z502,Z3847,Z502,Z502⟩,⟨Z1390,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1390,Z1390⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨(R u113 Z2933 113),Z7668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4202 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5300 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z6810,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3066⟩,⟨⟨Z1091,Z4556,Z1091,Z1091⟩,⟨(R u35 Z1825 35),Z5703,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2577 49),Z7010,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1144,Z4698,Z1144,Z1144⟩,⟨(R Z1869 u99 99),(R Z5764 u103 103),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2652 u20 20),Z7082,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z270 u8 8),Z3679,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z6138,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2815 127),Z7373,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z564 u79 79),Z3892,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1417,(R (R Z4901 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2280,Z6606,Z2280,Z2280⟩,Z2985⟩,⟨⟨(R Z958 u20 20),Z4350,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5482 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),Z6866,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3102⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,(R (R Z4758 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1953,Z5863,Z1953,Z1953⟩,⟨Z2681,Z7147,Z2681,Z2681⟩⟩,⟨⟨Z320,Z3733,Z320,Z320⟩,⟨Z1337,(R (R Z4844 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2175,Z6238,Z2175,Z2175⟩,⟨(R u64 Z2851 64),Z7505,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4010 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1452,(R Z5216 u79 79),Z1452,Z1452⟩,⟨(R u109 Z2313 109),Z6715,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3015⟩,⟨⟨(R u84 Z1021 84),Z4432,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1644 80),Z5587,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),Z6919,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,(R (R (R Z4777 u8 8) u72 72) u79 79),Z1199,Z1199⟩,⟨(R u35 Z1995 35),Z5986,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2754,Z7240,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z4862 u8 8) u72 72),Z1364,Z1364⟩,⟨Z2212,Z6369,Z2212,Z2212⟩,⟨Z2882,Z7555,Z2882,Z2882⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4038 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5270 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6756,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u84 Z1037 84),Z4508,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5657,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6965,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3616,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1234 84),(R (R Z4809 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2056 u8 8),Z6074,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2775,Z7324,Z2775,Z2775⟩⟩,⟨⟨(R Z508 u76 76),Z3856,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1396,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z6438,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,Z7707,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4216 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5419,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6821,Z2382,Z2382⟩,(R u64 Z3071 64)⟩,⟨⟨Z1108,Z4576,Z1108,Z1108⟩,⟨(R u34 Z1830 34),Z5721,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7017,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z4710,Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z5774,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u84 Z2661 84),Z7088,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z290,Z3690,Z290,Z290⟩,⟨Z1316,(R (R Z4831 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2133,Z6154,Z2133,Z2133⟩,⟨(R u127 Z2822 127),Z7378,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),Z5118,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2291 u76 76),Z6630,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2989⟩,⟨⟨(R u84 Z968 84),Z4360,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1567 29),Z5538,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u128 128),Z6885,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1178,(R (R Z4762 u8 8) u72 72),Z1178,Z1178⟩,⟨(R Z1971 u98 98),Z5879,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2713 113),Z7177,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3739,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1348,(R (R Z4849 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2185,Z6262,Z2185,Z2185⟩,⟨Z2856,Z7515,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4016 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5247 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3028⟩,⟨⟨(R u84 Z1025 84),Z4456,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6926,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3574,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1205,(R (R (R Z4781 u8 8) u72 72) u79 79),Z1205,Z1205⟩,⟨Z2031,Z6010,Z2031,Z2031⟩,⟨Z2758,Z7266,Z2758,Z2758⟩⟩,⟨⟨Z465,Z3799,Z465,Z465⟩,⟨Z1374,(R (R Z4866 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2222,Z6377,Z2222,Z2222⟩,⟨(R Z2890 u128 128),Z7612,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4130,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1493 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6768,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3055⟩,⟨⟨(R u84 Z1041 84),Z4536,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5674,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2550 113),Z6976,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1242,(R (R Z4814 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2073,Z6086,Z2073,Z2073⟩,⟨Z2779,Z7336,Z2779,Z2779⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1403,(R (R Z4885 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u12 Z2257 12),Z6470,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2962,Z7718,Z2962,Z2962⟩⟩,⟨⟨(R Z904 u20 20),(R Z4240 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),Z5436,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6826,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3081⟩,⟨⟨Z1114,Z4612,Z1114,Z1114⟩,⟨(R u34 Z1834 34),(R Z5729 u103 103),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z7042,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,Z4662,Z1131,Z1131⟩,⟨Z1862,Z5745,Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z7054,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨(R u29 Z1260 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6107,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2784,Z7346,Z2784,Z2784⟩⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,⟨Z1408,(R (R Z4891 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2269,Z6506,Z2269,Z2269⟩,⟨Z2975,Z7803,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z921 84),Z4316,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1533 93),(R Z5465 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6856,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z4724,Z1158,Z1158⟩,⟨(R u34 Z1925 34),(R Z5794 u103 103),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u84 Z2669 84),Z7100,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3710,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,(R (R Z4836 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u34 Z2151 34),Z6182,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2844,Z7489,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z3998 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1440,Z5145,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6662,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2994⟩,⟨⟨Z979,(R Z4390 u103 103),Z979,Z979⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5547,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6896,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3201⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3540,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1187,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1187,Z1187⟩,⟨(R Z1976 u98 98),Z5954,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2731 u125 125),Z7207,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z406,Z3760,Z406,Z406⟩,⟨Z1355,(R (R Z4854 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2192,Z6274,Z2192,Z2192⟩,⟨Z2867,Z7542,Z2867,Z2867⟩⟩,⟨⟨Z696,(R (R Z4026 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1476 29),(R Z5255 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3033⟩,⟨⟨(R u84 Z1030 84),Z4476,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5625 u103 103),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2522,Z6952,Z2522,Z2522⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1225 u8 8),(R (R Z4802 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨Z2768,Z7280,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z475 12),Z3823,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1384,(R (R Z4872 u8 8) u72 72),Z1384,Z1384⟩,⟨(R Z2240 u99 99),Z6402,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2921 113),Z7638,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4174,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6799,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u93 Z1077 93),Z4546,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 (R u34 Z1822 34) 35),Z5694,(R u35 (R u34 Z1822 34) 35),(R u35 (R u34 Z1822 34) 35)⟩,⟨(R Z2574 u98 98),Z6986,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z4680,Z1140,Z1140⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5753 u103 103),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2649,Z7062,Z2649,Z2649⟩⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,⟨(R u93 Z1287 93),(R (R Z4823 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2095 45),Z6118,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2797,Z7351,Z2797,Z2797⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3881,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1413,(R (R Z4896 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2274,Z6518,Z2274,Z2274⟩,⟨Z2982,Z7809,Z2982,Z2982⟩⟩,⟨⟨Z927,Z4336,Z927,Z927⟩,⟨Z1552,Z5471,Z1552,Z1552⟩,⟨(R Z2457 u16 16),Z6863,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1169,(R (R Z4755 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1940,(R Z5821 u103 103),Z1940,Z1940⟩,⟨(R u84 Z2673 84),Z7121,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3718,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1333,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1333,Z1333⟩,⟨Z2165,Z6210,Z2165,Z2165⟩,⟨(R u64 Z2848 64),Z7495,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4006 u8 8) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1446,Z5187,Z1446,Z1446⟩,⟨(R u45 Z2304 45),Z6682,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2998⟩,⟨⟨(R u84 Z1018 84),Z4416,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1627 u16 16),(R Z5560 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6911,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,(R (R (R Z4774 u8 8) u72 72) u79 79),Z1196,Z1196⟩,⟨(R u35 Z1984 35),Z5974,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2749,Z7227,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z3767,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,(R (R Z4859 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u35 Z2204 35),Z6350,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2873,Z7552,Z2873,Z2873⟩⟩,⟨⟨Z715,(R (R Z4033 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1484 93),(R Z5266 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6751,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u84 Z1034 84),Z4500,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u35 Z1773 35),Z5653,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u49 Z2526 49),Z6957,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3613,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1229,(R (R Z4806 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2047,Z6054,Z2047,Z2047⟩,⟨Z2772,Z7312,Z2772,Z2772⟩⟩,⟨⟨Z504,Z3849,Z504,Z504⟩,⟨Z1393,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1393,Z1393⟩,⟨Z2245,Z6426,Z2245,Z2245⟩,⟨(R u113 Z2934 113),Z7669,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4204 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5307 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3068⟩,⟨⟨Z1095,(R Z4558 u103 103),Z1095,Z1095⟩,⟨(R u35 Z1826 35),Z5705,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7011,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,Z4700,Z1145,Z1145⟩,⟨Z1871,(R Z5766 u103 103),Z1871,Z1871⟩,⟨(R Z2653 u20 20),Z7083,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z281,Z3682,Z281,Z281⟩,⟨Z1304,(R (R Z4828 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6142,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z7374,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z567 12),Z3966,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1419 12),(R (R Z5065 u79 79) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2282,Z6610,Z2282,Z2282⟩,Z2986⟩,⟨⟨(R Z959 u20 20),Z4354,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),Z5503,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2474 80),Z6874,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3503,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1173,(R (R Z4759 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1954,Z5864,Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z7152,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3735,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1343,(R (R Z4845 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2178,Z6242,Z2178,Z2178⟩,⟨Z2852,Z7506,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4012 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1454 84),(R Z5225 u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2314 109),Z6718,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3021 u63 63)⟩,⟨⟨(R u84 Z1022 84),Z4436,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1646 80),Z5595,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2513 113),Z6920,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3566,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1200,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1200,Z1200⟩,⟨(R u35 Z1996 35),Z5998,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2755,Z7241,Z2755,Z2755⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1367,(R (R Z4863 u8 8) u72 72),Z1367,Z1367⟩,⟨Z2218,Z6370,Z2218,Z2218⟩,⟨Z2885,Z7567,Z2885,Z2885⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4040 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5271 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6757,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3049⟩,⟨⟨(R u84 Z1038 84),Z4516,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5659,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u49 Z2531 49),Z6966,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨⟨Z194,Z3620,Z194,Z194⟩,⟨Z1236,(R (R Z4810 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2067,Z6078,Z2067,Z2067⟩,⟨Z2776,Z7325,Z2776,Z2776⟩⟩,⟨⟨(R Z509 u76 76),Z3857,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1400,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1400,Z1400⟩,⟨(R u12 Z2252 12),Z6450,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2949,Z7709,Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4224 u79 79) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5423 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6822,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3072⟩,⟨⟨Z1109,Z4580,Z1109,Z1109⟩,⟨(R u34 Z1831 34),Z5722,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2588 49),Z7022,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,Z4712,Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5775,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2663 84),Z7089,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z291,Z3691,Z291,Z291⟩,⟨Z1317,(R (R Z4832 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨(R u127 Z2828 127),Z7379,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z3990 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1426,(R Z5119 u103 103),Z1426,Z1426⟩,⟨(R Z2292 u76 76),Z6634,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z2990⟩,⟨⟨(R u84 Z969 84),Z4362,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),Z5539,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6887,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,(R (R Z4764 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1972 u98 98),Z5899,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2714 113),Z7180,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3741,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R (R Z4850 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2186 u98 98),Z6265,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 Z2857 64),Z7516,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z671,(R (R (R Z4018 u8 8) u72 72) u103 103),Z671,Z671⟩,⟨(R u29 Z1469 29),(R Z5249 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6726,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3029⟩,⟨⟨(R u84 Z1026 84),Z4458,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5610,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6929,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1210,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1210,Z1210⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨Z2760,Z7269,Z2760,Z2760⟩⟩,⟨⟨Z466,Z3800,Z466,Z466⟩,⟨Z1377,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1377,Z1377⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨(R Z2891 u128 128),Z7614,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4136,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1494 93),(R Z5279 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6771,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3057 64)⟩,⟨⟨Z1042,Z4538,Z1042,Z1042⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6977,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1245 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2077 u103 103),Z6090,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2780,Z7337,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z516 12),Z3868,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1404,(R (R Z4886 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u12 Z2258 12),Z6474,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2965,Z7724,Z2965,Z2965⟩⟩,⟨⟨(R Z906 u20 20),(R Z4244 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5439,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6831,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3082⟩,⟨⟨Z1117,Z4616,Z1117,Z1117⟩,⟨Z1835,Z5734,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z7046,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30846 ok30846)
