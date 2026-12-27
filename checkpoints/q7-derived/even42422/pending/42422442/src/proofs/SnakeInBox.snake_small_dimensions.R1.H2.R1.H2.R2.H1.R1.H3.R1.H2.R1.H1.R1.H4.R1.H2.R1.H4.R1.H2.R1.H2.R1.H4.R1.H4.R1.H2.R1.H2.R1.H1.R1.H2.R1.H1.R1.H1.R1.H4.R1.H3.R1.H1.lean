import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 8560226075896518934540) (lf 57349)) (node (lf 6510092319) (lf 7084306412609045069848) (lf 140753058463792) (lf 6510092319)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1062934734277804054) (lf 1990891) (lf 1990891))) (node (node (lf 11342520453) (lf 3342701) (lf 1044913185855569934) (lf 11342520453)) (node (lf 26940786647049) (lf 8855148809891132719132) (lf 8707908146763358076998) (lf 26940786647049)) (node (lf 127557309087880) (lf 112162266251316) (lf 127557309087880) (lf 127557309087880)) (node (lf 16040943787) (lf 138004279394360) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 878294296917508126) (lf 891795195497594902) (lf 12013707411)) (node (lf 1071961176664227982) (lf 92369580261406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 16912449614) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363537) (lf 1130537662861443182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7896026202252887867526) (lf 954870335466537012) (lf 936839987327270950) (lf 7896026202252887867526)) (node (lf 1107989974220062870) (lf 8855211866882985787432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 8781587002582412951560) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 9076870017950147264524) (lf 7158066364012550996100)) (node (lf 1351717) (lf 95667712540696) (lf 108857557303352) (lf 1351717)) (node (lf 11806208975238779568176) (lf 8855446056262632734764) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 140754334023716) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093899) (lf 3219847) (lf 1153003977911222292) (lf 112710479093899)) (node (lf 1044928033423917192) (lf 94568469331996) (lf 9076861048134287851600) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7822338321638029361206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 1130534361507938372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 878296496611885096) (lf 1153055655092715542) (lf 117108257235091)) (node (lf 4362477609) (lf 8264925058224903012382) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364932) (lf 10402881584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 8559919828922833928200) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 891803991590617126) (lf 31337759285257)) (node (lf 4362543129) (lf 9297969753449839362088) (lf 4362543129) (lf 4362543129)) (node (lf 6510321693) (lf 698139315632504846) (lf 6510321693) (lf 6510321693)) (node (lf 141303352131776) (lf 639588118806249484) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 747675606690611214) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 8265006119719660945432) (lf 135247849783352) (lf 8412526037914533249156)) (node (lf 11953940561512599404548) (lf 105564793733166) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 918841536568459288) (lf 891794095985967124) (lf 96217938911371)) (node (lf 59926672416781) (lf 8265006121918684200988) (lf 8781713156148537688168) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 1135012667535769664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 138002668650576) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822230220957885309074) (lf 13087604776) (lf 1098968476816900132) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 8265006123018195828766) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 137997836550152) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798679) (lf 666607515399782408) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286299) (lf 1080980471888609364) (lf 129749620293680) (lf 1286299)) (node (lf 1564851) (lf 918826688195428392) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1044920335231418382) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 8707601870102859120652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 1098956382189060110) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 8265105198911463276568) (lf 8707800059272789360708) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 123156980039726) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 138004547862576) (lf 1908841) (lf 1908841))) (node (node (lf 663567) (lf 878300893853155356) (lf 82467130572822) (lf 663567)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223439) (lf 1080976068271784012) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913489) (lf 138005084799064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421443301511) (lf 810743601377476654) (lf 936838888352776228) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 9298113863140357341214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385241) (lf 1130537656016338952) (lf 5973385241) (lf 5973385241)) (node (lf 7852597337) (lf 9002758780282980319240) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302559) (lf 7084252369413516525592) (lf 1044949469739221040) (lf 1302559)) (node (lf 8389107765) (lf 131952670539816) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 936833944576983060) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 140746883989516) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 9076734909961325903884) (lf 1138821)) (node (lf 794653) (lf 92369177608216) (lf 140753326932016) (lf 794653)) (node (lf 4228309023) (lf 105564659515436) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3309935) (lf 8707908115977032499214) (lf 11476770955)) (node (lf 57727112224777) (lf 6641584557038233780252) (lf 9076897071433748742214) (lf 57727112224777)) (node (lf 13758980235) (lf 9298113875234985246772) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 138005084799032) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 8560226081394077073430) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 7527046288075924013086) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 9298239993616737894484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314385) (lf 1108019657007087732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 1080971125033140276) (lf 1071947978161651750) (lf 1677910037)) (node (lf 3825655861) (lf 7084333443002902364200) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1130517865075179532) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 140746615881736) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 666610813397794830) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 810731501045317656) (lf 1098987168514752568) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 138550008840236) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3441021) (lf 81367618945044) (lf 112711552966797)) (node (lf 7181033515) (lf 95667980976156) (lf 1153056758496673872) (lf 7181033515)) (node (lf 112713566560397) (lf 12214452278) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 140754334285892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657349) (lf 878307491728326696) (lf 7674593222366639472676) (lf 86321931657349)) (node (lf 91882494649641645491191848) (lf 810734799580200990) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9003002017000365523092) (lf 698136016694919176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 9076428662987640897544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893705) (lf 954875284275494988) (lf 1044926379995103270) (lf 5972893705)) (node (lf 499755) (lf 7896026211044618059816) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3178833) (lf 936826793187737614) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 918817892102406168) (lf 1108013059601662008) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 112161863598126) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 16844783664) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 1134996726496591896) (lf 9002947938064399990804) (lf 95667109314694)) (node (lf 90673421184014633310388236) (lf 7822338307344378200092) (lf 1153056760912593012) (lf 90673421184014633310388236)) (node (lf 61028331806791) (lf 9298113881832055013440) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192090799) (lf 1071971067906097179) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 864785697394393132) (lf 936838887815708708) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1130512367248523272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805928259798) (lf 8781325793804024987656) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1286173) (lf 1135030262339436640) (lf 17180327984) (lf 1286173)) (node (lf 1466539) (lf 9298077839840896450600) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 1071941932995690510) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 8560036924712169029644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8560172033800502018062) (lf 13355835527)) (node (lf 1384489) (lf 123155503644696) (lf 1107993268392230980) (lf 1384489)) (node (lf 13356277897) (lf 7896026217641687826484) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 138005084799024) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435924489) (lf 918823944650850332) (lf 82469278056470) (lf 5435924489)) (node (lf 91276186993368266130636814) (lf 123155772080156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965261) (lf 8855392030659290234956) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 1062977065811017832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118207768879239) (lf 107214061289518) (lf 9002947946860493013028) (lf 118207768879239)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 140754333794312) (lf 761931) (lf 761931)) (node (lf 1693418338862694456) (lf 1044909887320358920) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 855771350710796430) (lf 8855139800492854706200) (lf 1107999865461932080) (lf 855771350710796430)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 1062934734143586324) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 1044912086343680012) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1098955282677694476) (lf 1138823)) (node (lf 794689) (lf 7822194189957278826520) (lf 1108019656671526960) (lf 794689)) (node (lf 12953575583) (lf 112161729380396) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 90170355810340) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3482023) (lf 9003083042754686468110) (lf 13624500363)) (node (lf 57728185999369) (lf 8264898035527627112476) (lf 1098992666073038928) (lf 57728185999369)) (node (lf 59928551710789) (lf 123157382692916) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1130512371275055172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 107212987547678) (lf 1107967979624792086) (lf 46732801155093)) (node (lf 62126769446959) (lf 8855211861385427648542) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610133) (lf 9298167937122211463254) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 5239505895649074839560) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410071) (lf 864791194952532022) (lf 891803990382542886) (lf 3825410071)) (node (lf 3825655849) (lf 8855220874082240544808) (lf 3825655849) (lf 3825655849)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 141304224686305) (lf 9076897037348888281096) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 7674521152677973508110) (lf 4630814725)) (node (lf 99517145063557) (lf 7084369463003828371480) (lf 1062963868517138488) (lf 99517145063557)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1130517866820010022) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707914) (lf 3383707) (lf 1044916484390125588) (lf 918828892453707914)) (node (lf 11745452171) (lf 98966515908636) (lf 1108013059601662040) (lf 11745452171)) (node (lf 130306155323533) (lf 123157516910646) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167084) (lf 1062958374113345606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108257235077) (lf 963877533915988008) (lf 90163711967268) (lf 117108257235077)) (node (lf 12148170899) (lf 9297969747952281223198) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 698140414741495816) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 639585917635510280) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84122707067016) (lf 1135019267223158860) (lf 9003056034351061729318) (lf 84122707067016)) (node (lf 417835) (lf 100066832859176) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 137998239203342) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 675616913140924428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 1071934784022118414) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 112160387203096) (lf 1108019656671526968) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 11677581358) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 138001997414448) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 878288799225069596) (lf 9076843000750429503508) (lf 1006739465)) (node (lf 130304812884109) (lf 112160655638556) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 117660629778496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796782) (lf 1130537660848177232) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447049751) (lf 94568939372588) (lf 140748494667812) (lf 47832447049751)) (node (lf 134702322573461) (lf 112160789856286) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 137997836812296) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805122822326) (lf 738665108900970504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 121506572181645) (lf 1135039060579942512) (lf 1107993268392067120) (lf 121506572181645)) (node (lf 2056363) (lf 11274928168) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 140747018821646) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 891789696731316236) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3514795) (lf 9076689875064563744782) (lf 1122313)) (node (lf 57727112241189) (lf 6346391615862070296604) (lf 936857580050448454) (lf 57727112241189)) (node (lf 15638077637) (lf 864790089736650804) (lf 15638077637) (lf 15638077637)) (node (lf 132506789388457) (lf 17181138992) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 401417) (lf 1008895937198424092) (lf 891795194289520662) (lf 401417)) (node (lf 96218744414351) (lf 6346436652957855711262) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 131955086458956) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 1130538761970434152) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145171) (lf 1135002774548742190) (lf 1107975676206186532) (lf 118209782145171)) (node (lf 135801968418983) (lf 9298239963929923944478) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 738675560435449868) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 1107960283043069960) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140077751713934) (lf 711652309242986520) (lf 130849266401328) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 85222217875478) (lf 1925349) (lf 1925349)) (node (lf 3522861) (lf 7674728317161321299980) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 9076842996352382992396) (lf 1204363)) (node (lf 1351843) (lf 6715398552731947221016) (lf 936856480001851448) (lf 1351843)) (node (lf 864796144030826654) (lf 116559775957036) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3449251) (lf 1153055654555844622) (lf 5167620109)) (node (lf 128104447385737) (lf 7527046286976412385308) (lf 9003056057440805912656) (lf 128104447385737)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 1044942876092203076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 83418980840614172431630340) (lf 1080971123556745246) (lf 1153049058022850582) (lf 83418980840614172431630340)) (node (lf 62125695672361) (lf 7527055295275178770462) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 131956428636256) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 630578718380752904) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846103) (lf 918839888039215168) (lf 1062940778772758566) (lf 48932092846103)) (node (lf 3825639465) (lf 7527082322370501181480) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 141304157569248) (lf 639588116121894924) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 6125057700878335901710) (lf 13221568645)) (node (lf 125905692565637) (lf 100065759117336) (lf 127550328864824) (lf 125905692565637)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 783715955561054232) (lf 936830091722686484) (lf 3154370575)) (node (lf 26941055131685) (lf 100066027552796) (lf 1108016358136594520) (lf 26941055131685)) (node (lf 130306960629901) (lf 8265060184905422045248) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 1130537660177088582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 1134999476013858856) (lf 90165859450916) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 9002650693891923230728) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268868744) (lf 131954482479182) (lf 108856349229104) (lf 10268868744)) (node (lf 1548467) (lf 8265006128515753967656) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 1153003977374351372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 882783596854050830) (lf 4764917767)) (node (lf 127005875314855) (lf 10201186328) (lf 8560181070686570725444) (lf 127005875314855)) (node (lf 12027664488512300269574) (lf 8265105211006091182126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 16845045808) (lf 16577781959) (lf 16577781959))) (node (node (lf 122889) (lf 878296495806578716) (lf 8560027923010472411158) (lf 122889)) (node (lf 1062952877763674252) (lf 7896161312436369653788) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 131954281152576) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 138004279394392) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 1080971124496269356) (lf 7674737337554715590692) (lf 84023517546408279781031942)) (node (lf 846776247694688404) (lf 1134993975838097438) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106603545) (lf 1130533257969762312) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913337) (lf 747672308155727880) (lf 7986913337) (lf 7986913337))) (node (node (lf 990878240020267148) (lf 5829873772398985314328) (lf 1071965570347876400) (lf 990878240020267148)) (node (lf 4362575917) (lf 117659019165736) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 85222083657748) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 1062926485121531916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10268778631) (lf 3228009) (lf 8781587005880947834894) (lf 10268778631)) (node (lf 31338833174537) (lf 7526983236581629083676) (lf 1071965570348023878) (lf 31338833174537)) (node (lf 127557309087940) (lf 105565196386356) (lf 127557309087940) (lf 127557309087940)) (node (lf 7449976939) (lf 138001997414456) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457404407816) (lf 1135014318951071772) (lf 1107967979624529942) (lf 10035389090457404407816)) (node (lf 855780147877691534) (lf 756691604051656734) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1080981565829988430) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 1099008061853302892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145159) (lf 864790095440904244) (lf 1153055656032239652) (lf 118209782145159)) (node (lf 855784546461073558) (lf 7084324435803647606824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 137998104920076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 1044909887320424456) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 253977) (lf 8855148807692109463576) (lf 1062977062656868400) (lf 253977)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 7674737324360576057356) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 8707800028486463782924) (lf 155653)) (node (lf 237593) (lf 7822176175558769311768) (lf 1071986461069115440) (lf 237593)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315))) (node (node (lf 11342651529) (lf 3162479) (lf 1071934784022446094) (lf 11342651529)) (node (lf 57727649128485) (lf 9297870667660967264284) (lf 8781695123058330501190) (lf 57727649128485)) (node (lf 127557309071496) (lf 1008905279020580916) (lf 127557309071496) (lf 127557309071496)) (node (lf 15772246187) (lf 129752774836280) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 8560181045397803286550) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 6420241643651337650206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 1108016358472204398) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026205551489900678) (lf 963877534721294388) (lf 91265371078694) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 9076734907762302648328) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3195205) (lf 9076897039547911536652) (lf 1089541)) (node (lf 29140078370853) (lf 6715425574329711493144) (lf 1044943972181000248) (lf 29140078370853)) (node (lf 12953567420) (lf 9298167914032467279916) (lf 12953567420) (lf 12953567420)) (node (lf 15906709733) (lf 91269867372582) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3375485) (lf 7674584206371291693076) (lf 95118293049477)) (node (lf 127554691580040) (lf 7084333436405832597532) (lf 1153051260938453072) (lf 127554691580040)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 1130537660042870852) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 783718705078321192) (lf 1153056754604359702) (lf 99516339626131)) (node (lf 62126769446953) (lf 8855220868584682405918) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 129752774959212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566517) (lf 8707493781512778776584) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945329673) (lf 12886237248) (lf 8560181054193896308774) (lf 48929945329673)) (node (lf 3825541145) (lf 7084369471799921393704) (lf 3825541145) (lf 3825541145)) (node (lf 6241820749) (lf 1130485979371716622) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8559928838321111941132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 7674593210272011567118) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8855301930079440338968) (lf 1062977062656868408) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 7822338317239982850094) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 107212584894488) (lf 8560181044298291658772) (lf 96217938911367)) (node (lf 59926403915789) (lf 8855301932278463594524) (lf 9076861061328427384936) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 12885540928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995278) (lf 1130531063778312272) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7822230218758660702340) (lf 783720904101576748) (lf 1107975676205858852) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 8855301933377975222302) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 882790748243132424) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 666607517547266056) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302683) (lf 1135023665269669972) (lf 130849266139184) (lf 1302683)) (node (lf 1564843) (lf 7822338313941447966760) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 9002749775282748817420) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 1107963581578018830) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 117657945423896) (lf 1153035866970128452) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 131953073193006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161895) (lf 130852286480432) (lf 7584161895) (lf 7584161895))) (node (node (lf 5436219407) (lf 878301993364799516) (lf 882787994900496406) (lf 5436219407)) (node (lf 61026184060967) (lf 8265105201110486532124) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965263) (lf 13690847308) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913457) (lf 135248185573464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985504407) (lf 819750800632234030) (lf 8560226089090658467876) (lf 100615985504407)) (node (lf 1098981675319459988) (lf 116558836432926) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288921) (lf 1107970729612066824) (lf 6510288921) (lf 6510288921)) (node (lf 7852597305) (lf 74770549178376) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080563215) (lf 7526974227183351070744) (lf 1062963868517138480) (lf 2080563215)) (node (lf 4094009373) (lf 138549740404776) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1130517865612050452) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 882782497342423052) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1153035863212032012) (lf 1204357)) (node (lf 6510092317) (lf 6420241640352802766872) (lf 1099009158747635760) (lf 6510092317)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 747687708499165220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3375473) (lf 9003056021156922195982) (lf 13624254603)) (node (lf 31339370061833) (lf 6715371533333206204444) (lf 1044949469739286608) (lf 31339370061833)) (node (lf 15772246155) (lf 116560312827956) (lf 15772246155) (lf 15772246155)) (node (lf 62129722662957) (lf 138005219033144) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1153035863883120662) (lf 1220629)) (node (lf 62125695688749) (lf 7822194193255813709854) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 1130538762775740532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759301653) (lf 1135006073083625524) (lf 1098969576328527910) (lf 31337759301653)) (node (lf 35737953558569) (lf 783718699374067752) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 85221547114508) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 9076861008551869251592) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 7674512145478718750734) (lf 2483134469)) (node (lf 99517413531813) (lf 7822230218754297856024) (lf 1107994367903711288) (lf 99517413531813)) (node (lf 17181450430) (lf 8264952088618760306734) (lf 17181450430) (lf 17181450430)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 3473789) (lf 891794094777827348) (lf 774704907278172292)) (node (lf 11745468587) (lf 7527082315773431414812) (lf 1062977062656868440) (lf 11745468587)) (node (lf 130305886871693) (lf 116560447045686) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130517868967493702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339658901) (lf 918826693899681832) (lf 8560036937906308562980) (lf 99516339658901)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1130481580922486792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706483601589) (lf 6051171642093026263048) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5973155865) (lf 963882483530252364) (lf 1107976775717814310) (lf 5973155865)) (node (lf 499739) (lf 8264961092519480180776) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 85221681004558) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 8707529812508821061644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 78071231545358) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 7822338305145354944536) (lf 1071986461069115448) (lf 88859811120685952419553314)) (node (lf 13758931077) (lf 963865983540903982) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 107762541953072) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988618) (lf 10939990040) (lf 1062930883168370708) (lf 95668115988618)) (node (lf 90673421238059478307651596) (lf 8265060165114212745244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 116561118134336) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 1071971070926241872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 878307491996762156) (lf 1044925280483213348) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 8265060166213724373022) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 936833943771676680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805928259766) (lf 9076473698983914684424) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1946329101) (lf 15033720928) (lf 936856480001851440) (lf 1946329101)) (node (lf 1466523) (lf 112161460944936) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1071934784895041550) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 8707610877302113878028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 7674737325460087685134) (lf 11208417415)) (node (lf 26940786663461) (lf 131951596797976) (lf 8707908145663846449220) (lf 26940786663461)) (node (lf 15638077639) (lf 8264961099116549947444) (lf 15638077639) (lf 15638077639)) (node (lf 132506789404841) (lf 135250333057072) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 401421) (lf 918841536836894748) (lf 1098960780235505686) (lf 401421)) (node (lf 91277957880799342247591950) (lf 9298239962830412316700) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7584096337) (lf 116561923440716) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 1130533264412213352) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782161559) (lf 954870335063883822) (lf 9076734923155465437220) (lf 118209782161559)) (node (lf 65424767508503) (lf 8855446048566051340318) (lf 65424767508503) (lf 65424767508503)) (node (lf 761883) (lf 698136016963354636) (lf 761883) (lf 761883)) (node (lf 1693417238545760312) (lf 1062924286098276360) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 999886538786652302) (lf 85772107743256) (lf 140751447654448) (lf 999886538786652302)) (node (lf 12953559213) (lf 8855220876281263800364) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 1130533258775068692) (lf 140752589652176) (lf 140752589652176)) (node (lf 3440941) (lf 1062926485121597452) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1107962482066653196) (lf 1204359)) (node (lf 10625756967207314882584) (lf 8264916047727113371672) (lf 140753863868464) (lf 10625756967207314882584)) (node (lf 12819292335) (lf 1008900880974069804) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 9076870019049658892302) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 8855193845887406506012) (lf 1107999865461997648) (lf 92919941079177)) (node (lf 42336231399437) (lf 9298239976024551850036) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 936856485035114564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 1008895937332641822) (lf 140747555405846) (lf 46732801187861)) (node (lf 7583703087) (lf 9297933719155262193694) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 123159664394326) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 5534653800828964536328) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972893719) (lf 1080971125167358006) (lf 936839987327336486) (lf 5972893719)) (node (lf 3825655833) (lf 9297942731852075089960) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 141304224686273) (lf 1153055654153191432) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 675618015336906766) (lf 9463472261)) (node (lf 125906229469349) (lf 819738700300075032) (lf 1071971067906097208) (lf 125906229469349)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 137999850078246) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 734173610880778264) (lf 1098959680723877908) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 7527091322972686172188) (lf 1071986461069115480) (lf 15772016811)) (node (lf 130306960629957) (lf 131953610063926) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1130533262130511942) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136316053) (lf 1008898686447255592) (lf 882795691481890852) (lf 117110136316053)) (node (lf 16308936883) (lf 98966650126366) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1130485978969063432) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980628) (lf 7674485120582419595272) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84122707067016) (lf 13691805772) (lf 9076870032243798425638) (lf 84122707067016)) (node (lf 1007659) (lf 7527136365566029725736) (lf 1007659) (lf 1007659)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 7674521151578461880332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 1098956382188994574) (lf 2617368583)) (node (lf 100617059377319) (lf 963853888912998424) (lf 140753863868472) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 114359611818032) (lf 16577847527) (lf 16577847527))) (node (node (lf 122893) (lf 756694358065217564) (lf 738672805482364950) (lf 122893)) (node (lf 846771849111306380) (lf 1008892084881047580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 8855446067257749012544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268718) (lf 1130538760359821392) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 84023517546408279848181778) (lf 107213927071788) (lf 7305793448880598712356) (lf 84023517546408279848181778)) (node (lf 103915996881045) (lf 963857187447881758) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1044920334828765192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 738665109437841416) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121508719730837) (lf 16107724912) (lf 936857579513495600) (lf 121508719730837)) (node (lf 2056347) (lf 8855392010868080934952) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 140754333843470) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 936825693676109836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2751668233) (lf 3162467) (lf 936826793724870670) (lf 2751668233)) (node (lf 31339370061863) (lf 6420178592157042720796) (lf 1153035867104346182) (lf 31339370061863)) (node (lf 14027366537) (lf 7822284277342989189172) (lf 14027366537) (lf 14027366537)) (node (lf 15638241449) (lf 17180876848) (lf 15638241449) (lf 15638241449))) (node (node (lf 663561) (lf 1080953531236483100) (lf 936831191234314262) (lf 663561)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 132506252353741) (lf 138552156323916) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 140754334580840) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 100615985488007) (lf 1135014320159031342) (lf 8707908128071660404772) (lf 100615985488007)) (node (lf 135801968418967) (lf 131951999451166) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 747682759690207244) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 140746615554056) (lf 2056435) (lf 2056435))) (node (node (lf 253981) (lf 7822131139562495524888) (lf 134148203937840) (lf 253981)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 137998776008726) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 882782498684698636) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 8781713105571002810380) (lf 1335435)) (node (lf 1368227) (lf 7084333434206809341976) (lf 1044942872669356088) (lf 1368227)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167751181) (lf 3506553) (lf 1153056754067488782) (lf 5167751181)) (node (lf 92919873962120) (lf 7895981168451274506268) (lf 9076843033735778336848) (lf 92919873962120)) (node (lf 59929625468997) (lf 9298023804341949300790) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 1130531062973005892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83418980840616371656237060) (lf 10940039198) (lf 1153051257046138902) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 783713201815928862) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319253) (lf 138553498501216) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 7305541231908302716936) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 1008911880586788928) (lf 1107976775717552166) (lf 1677893641)) (node (lf 3825639449) (lf 810740297138339880) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 141304157569216) (lf 639588116658765836) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 738668407435853838) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 7527136356769936703512) (lf 129749620555832) (lf 6641602578041397330052)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130533259983028262) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301854223) (lf 810737553325326360) (lf 81369766494228) (lf 5301854223)) (node (lf 59926403964965) (lf 7527136358968959959068) (lf 140753461166168) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130538759688732742) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1135014319756378152) (lf 1044925280483147812) (lf 117110136283269)) (node (lf 1482805) (lf 7527136360068471586846) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 85221278351368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 9076437670186895654920) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 138551552344142) (lf 114354578456624) (lf 1269787)) (node (lf 1548459) (lf 8855301938875533361192) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 936833944174329870) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 738667307924226060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 936826793187803150) (lf 4765048839)) (node (lf 100617059360903) (lf 7896161310237346398232) (lf 9002902928456405270596) (lf 100617059360903)) (node (lf 12027736546106338197510) (lf 8855401021365870575662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 127553751547952) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288457225) (lf 783715955829489692) (lf 1153011674626949142) (lf 3288457225)) (node (lf 8707709974640019669132) (lf 8265096193911231774748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 138551351017536) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 129752774836312) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 1135001675037114412) (lf 891802892078989348) (lf 87421443301523)) (node (lf 1098981675319574692) (lf 10603839518) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288983) (lf 1071941932593037320) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 747672308692598792) (lf 7986815065) (lf 7986815065))) (node (node (lf 990895282651873428) (lf 6198808653873847435288) (lf 1098987168514752560) (lf 990895282651873428)) (node (lf 8389140541) (lf 9298167911833444024360) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 137998641856532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 1071933684510490636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11342520455) (lf 3309929) (lf 9002947934765865107470) (lf 11342520455)) (node (lf 57728185999399) (lf 7822131141761518780444) (lf 1098987168514900038) (lf 57728185999399)) (node (lf 114362498449544) (lf 8265060178308352278580) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040960235) (lf 114359611818040) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 10940022812) (lf 140747555143702) (lf 1204243)) (node (lf 1071961176664260774) (lf 7895963155152276619294) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 14362001486) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 1130537662727225452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 918833290969448500) (lf 91263223595046) (lf 6715326495144419672198)) (node (lf 1107989974220161190) (lf 7527046293573482151976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 85221546852364) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 1071931485487300616) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509813785) (lf 86871619387416) (lf 1071984262045827120) (lf 6509813785)) (node (lf 16980091037) (lf 98967589650476) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1130517865746268182) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 8560181039900245147660) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 8781587004781436207116) (lf 155655)) (node (lf 6509797401) (lf 8264898033328603856920) (lf 1099008059235991600) (lf 6509797401)) (node (lf 4362592287) (lf 8265006130714777223212) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283))) (node (node (lf 756688309476966532) (lf 3244399) (lf 1098956382189322254) (lf 756688309476966532)) (node (lf 31338833158153) (lf 86871887822876) (lf 9003056051943247773766) (lf 31338833158153)) (node (lf 5302231115) (lf 12080234548) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 138004547862584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 1153030366324899862) (lf 12013723795)) (node (lf 26941189365801) (lf 6641602572536254922782) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309215443) (lf 9298167936022699835476) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 1130538762373087342) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551422750854) (lf 1008905283517022260) (lf 1044926379994775590) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 94569274638376) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 1153035862943596552) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1153055654421626892) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 7084360455804573614104) (lf 1062958370958917688) (lf 88255274414894044227608610)) (node (lf 140750441922748) (lf 123156845821996) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 137999849750566) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3391869) (lf 8560027921910960783380) (lf 112710479093893)) (node (lf 127554691563656) (lf 7895990175650529263644) (lf 9076870055333542608976) (lf 127554691563656)) (node (lf 130306155323595) (lf 112162400469046) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 1130538759554515012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108525670547) (lf 878297596123529256) (lf 747687701318516772) (lf 117108525670547)) (node (lf 7583703081) (lf 95668115193886) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269653364884) (lf 698134917183275016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 8781280757807751200776) (lf 7852433461) (lf 7852433461))) (node (node (lf 48932092846101) (lf 13087801408) (lf 8560226090190170095654) (lf 48932092846101)) (node (lf 94298575369917379513745432) (lf 7527091329569755938856) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8389369941) (lf 738675560569667598) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 8781289767206029213708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 1153012773601722382) (lf 13221798021)) (node (lf 1368103) (lf 9298023787849274884120) (lf 1071984262045827128) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 8265060175009817395246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 140754334040102) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 1008895936929988632) (lf 9002902902068126203924) (lf 783713206178758790)) (node (lf 90671650296583557193433100) (lf 9298023790048298139676) (lf 9076897090125446414440) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 8265096213702441074752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 1062963871671484496) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957683957892) (lf 878297596391964716) (lf 140748494602276) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 9298023791147809767454) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976533143) (lf 1130511267736879112) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805995245751) (lf 7674521149379438624776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269907) (lf 1135023667417153620) (lf 134148203675696) (lf 1269907)) (node (lf 1564827) (lf 8265060171711282511912) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 747674507178983436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 140747018272782) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 8855446045267516456984) (lf 1044942872669519940) (lf 8486322021408760414342)) (node (lf 14027382981) (lf 138550143057966) (lf 14027382981) (lf 14027382981)) (node (lf 7584161833) (lf 138004682096688) (lf 7584161833) (lf 7584161833))) (node (node (lf 106505) (lf 864780749122306076) (lf 891795194289455126) (lf 106505)) (node (lf 61026184060943) (lf 117658213859356) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 7896161338824648720460) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 138005219033176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171548823) (lf 864786796906020910) (lf 8707800041680603316260) (lf 118208171548823)) (node (lf 1499191) (lf 8265105202209998159902) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565912) (lf 1130538755527983112) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7852466233) (lf 936823494652854280) (lf 7852466233) (lf 7852466233))) (node (node (lf 86441664369572064459407374) (lf 7895909108658213191704) (lf 1071971067906097200) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 7084333445201925619756) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 137998642118676) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 936825693676175372) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1044912086343942156) (lf 1335429)) (node (lf 532505) (lf 6641602569237720039448) (lf 1108016358136594480) (lf 532505)) (node (lf 12953575607) (lf 8265060173910305767468) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 90170355744804) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3408241) (lf 9076842997451894620174) (lf 11476787339)) (node (lf 57728186064937) (lf 7084306414808068325404) (lf 1062963868517204048) (lf 57728186064937)) (node (lf 1053954476615417994) (lf 117659824472116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 17181925432) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 864780749256523806) (lf 1044917583902081046) (lf 29139004497941)) (node (lf 3288719401) (lf 7895981169550786134046) (lf 3288719401) (lf 3288719401)) (node (lf 64327403610181) (lf 138552693194836) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731804368) (lf 140754334679156) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 48929945346069) (lf 1135014320561684532) (lf 1107976775717486630) (lf 48929945346069)) (node (lf 35737953558553) (lf 7822203205952626606120) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 137998105247756) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 1153051256106614792) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 675618012652552206) (lf 4630618117)) (node (lf 95119098552453) (lf 8264952076524132401176) (lf 114355115524152) (lf 95119098552453)) (node (lf 17181450428) (lf 98967723868206) (lf 17181450428) (lf 17181450428)) (node (lf 15906676933) (lf 1130512369261789222) (lf 15906676933) (lf 15906676933))) (node (node (lf 918820095354028164) (lf 3506557) (lf 936830091722620948) (lf 918820095354028164)) (node (lf 11611234443) (lf 8264952078723155656732) (lf 1071984262045827160) (lf 11611234443)) (node (lf 130306155323589) (lf 117659958689846) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 138001997561926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 918841537642201128) (lf 8707610890496253411364) (lf 117108525703317)) (node (lf 3691421747) (lf 7896017198347805163550) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 6124958618387998687240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846089) (lf 1080976071694614604) (lf 8707908129171172032550) (lf 48932092846089)) (node (lf 516147) (lf 8855256902879259574312) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 137998239137806) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9002677717688710758412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1044913185855242254) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 8265060162915189489688) (lf 1099008059235991608) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 1008901980485697582) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 138001863180336) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988614) (lf 13087473688) (lf 1098959680724205588) (lf 95668115988614)) (node (lf 90673421238059478307602444) (lf 8855355975473992138780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028331806735) (lf 8265105220901695832128) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268774) (lf 1071971068778758224) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 47830836387863) (lf 918828892922937388) (lf 1062939679261130788) (lf 47830836387863)) (node (lf 99517816152213) (lf 8855355976573503766558) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1130517864806744072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805928128694) (lf 1153003977105915912) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 85837127663780156267462668) (lf 15033983072) (lf 107758045659184) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 1008898681950814248) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 1130534357884059662) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 9076545758776975998988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 891790797451083790) (lf 13355901063)) (node (lf 31338833174565) (lf 138548666662936) (lf 9003056050843736145988) (lf 31338833174565)) (node (lf 14027382921) (lf 100067638165556) (lf 14027382921) (lf 14027382921)) (node (lf 15638257833) (lf 138005219033136) (lf 15638257833) (lf 15638257833))) (node (node (lf 663565) (lf 107212853329948) (lf 1107967979624464406) (lf 663565)) (node (lf 91277957943850287122169870) (lf 131951865233436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078771788) (lf 117661435084876) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129454063665) (lf 1130534363923857512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985488019) (lf 1008901984982138926) (lf 1153035864822644772) (lf 100615985488019)) (node (lf 65424633159703) (lf 9298167906335885885470) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 698139315498287116) (lf 778323) (lf 778323)) (node (lf 2056315) (lf 1071931485487235080) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459926) (lf 6641539518842936737816) (lf 127550328864816) (lf 999903581552459926)) (node (lf 12953559197) (lf 95669054717996) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1130534358286712852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 1098955282677432332) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 8707908114877520871436) (lf 1335431)) (node (lf 303139) (lf 8855211858086892765208) (lf 140753998102576) (lf 303139)) (node (lf 12819292319) (lf 8265096202707324796972) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 90170356072484) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3408249) (lf 1153052356020912142) (lf 1155085)) (node (lf 128104447402149) (lf 92369446043676) (lf 8707908152260916215888) (lf 128104447402149)) (node (lf 59928820162629) (lf 131953475846196) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130517868833275972) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46732801122309) (lf 1008913529518686238) (lf 8707908120375079010326) (lf 46732801122309)) (node (lf 35737416605737) (lf 94568603549726) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 131955757547606) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 6051162634893771505672) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 12215148598) (lf 91265371144230) (lf 31337759301641)) (node (lf 4362543157) (lf 95668786282536) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 141304224555201) (lf 1153056753664835592) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 9076473702282449567758) (lf 10000343173)) (node (lf 99517413499013) (lf 7896026202248525037592) (lf 1098992666072973368) (lf 99517413499013)) (node (lf 1630403) (lf 7527136368864564609070) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828892453707908) (lf 878288798956634136) (lf 1107966880112836628) (lf 918828892453707908)) (node (lf 15771984011) (lf 7896026204447548293148) (lf 1099008059235991640) (lf 15771984011)) (node (lf 121509793800333) (lf 138550679928886) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 1071965573368102982) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626117) (lf 1080956280485314600) (lf 891802890870849572) (lf 99516339626117)) (node (lf 12282388627) (lf 7084369466302363254814) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 738675560167014408) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980596) (lf 639585919782993928) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268885140) (lf 116561319460942) (lf 1153052357631524902) (lf 10268885140)) (node (lf 94905178124558540946620442) (lf 864783492666884136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130511268139532302) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 8707538819708075819020) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 1107963581577953294) (lf 4764852231)) (node (lf 127005338443943) (lf 1008889885857792024) (lf 140753998102584) (lf 127005338443943)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 138002668585008) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288457229) (lf 878294296783290396) (lf 738672806019235862) (lf 3288457229)) (node (lf 1062952877763674276) (lf 1080949679992717340) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 9298167925027583557696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436235950) (lf 140751447654427) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 84023517546404981246148614) (lf 963877534184423468) (lf 7674728330355460833316) (lf 84023517546404981246148614)) (node (lf 134702859460757) (lf 1008893184392675358) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348821) (lf 1130531058946473992) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 7674584199774221926408) (lf 7986913385) (lf 7986913385))) (node (node (lf 121508719730829) (lf 16912769148) (lf 108857557303344) (lf 121508719730829)) (node (lf 9224227824150015983770) (lf 9298113868637915480104) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 738675560972320788) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 76971719917580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061028098481635332) (lf 3178857) (lf 8560226076996030562318) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 6641539521041959993372) (lf 1044943972181147718) (lf 26940786663433)) (node (lf 15637979273) (lf 8265006135112823734324) (lf 15637979273) (lf 15637979273)) (node (lf 16175145129) (lf 17181925424) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436219401) (lf 1080971123422527516) (lf 82469278122006) (lf 5436219401)) (node (lf 131403384938639) (lf 6715371534432717832222) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079633) (lf 14227767374) (lf 16175079633) (lf 16175079633)) (node (lf 13577312604388730732592) (lf 1071986464089030764) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118208171532423) (lf 11678277678) (lf 9003056033251550101540) (lf 118208171532423)) (node (lf 135802505322663) (lf 138549069316126) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 1130494775330652172) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 936823494652919816) (lf 2056427) (lf 2056427))) (node (node (lf 4362330141) (lf 7895918115857467949080) (lf 135247849783344) (lf 4362330141)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 137998776074262) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 8560172032700990390284) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 9003074034455920082956) (lf 1597579)) (node (lf 1400995) (lf 783709903281045528) (lf 1062957271447273528) (lf 1400995)) (node (lf 4362575921) (lf 8855401020266358947884) (lf 4362575921) (lf 4362575921)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3539321) (lf 675621311187435540) (lf 42334217805837)) (node (lf 127554691580068) (lf 8264916049926136627228) (lf 1153049061915164752) (lf 127554691580068)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1062957274601717828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657363) (lf 13087522846) (lf 1153052356557783062) (lf 86321931657363)) (node (lf 62126769446957) (lf 7822203200455068467230) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 138554572243056) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 7674476113383164837896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 1080969474624847936) (lf 7305793449980110340134) (lf 3825410069)) (node (lf 35737953443865) (lf 7822230227550390878248) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 140747891376140) (lf 6510321741) (lf 6510321741)) (node (lf 141304157438144) (lf 7305550241306580729868) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 738668407972724750) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 864774696573861912) (lf 130849266401336) (lf 8412526040113757855906)) (node (lf 11953940565911115702338) (lf 8265006131814288850990) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1071947981182058534) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301985295) (lf 864780748853870616) (lf 1044916484390191124) (lf 5301985295)) (node (lf 26941055082509) (lf 7822284264148849655836) (lf 1108019656671527000) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1008911876090347584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929839) (lf 140754334302278) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 6641530511650192507012) (lf 11274616867) (lf 1062939679261065252) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 864777995108745246) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 137997836484616) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041811574325428) (lf 1152999579059339272) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 237595) (lf 1597518) (lf 5906038832) (lf 237595)) (node (lf 1548443) (lf 9298023796645367906344) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 85221681332238) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 738667308461096972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 78071231610894) (lf 9597689991)) (node (lf 127005875364007) (lf 8265096191712208519192) (lf 936856480538820676) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 117659421818926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 138004279394352) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435940873) (lf 878297595318222876) (lf 747680004737122326) (lf 5435940873)) (node (lf 1062952877763625100) (lf 8855392004271011168284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 954875276826361932) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 138004547862616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 11544059948) (lf 8560181053094384680996) (lf 100615582834835)) (node (lf 1098981675319574676) (lf 7896161313535881281566) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973401625) (lf 1130534357481406472) (lf 5973401625) (lf 5973401625)) (node (lf 7986815033) (lf 7674593206973476683784) (lf 7986815033) (lf 7986815033))) (node (node (lf 990895282651873420) (lf 6346382606463792283672) (lf 1107994367903711280) (lf 990895282651873420)) (node (lf 4094074925) (lf 123156577386536) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 1130511268542185492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 1098955282677366796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92919001325701) (lf 3244397) (lf 9076734911060837531662) (lf 92919001325701)) (node (lf 57727112241161) (lf 7895918118056491204636) (lf 1107994367903858758) (lf 57727112241161)) (node (lf 1044949476048404616) (lf 8855355988668131672116) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906726091) (lf 138002668585016) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 13087506460) (lf 8560172038198548529174) (lf 1543675923)) (node (lf 1071952929991475342) (lf 8264898036627138740254) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718215763) (lf 15033172046) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363561) (lf 1108015261108060268) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7895918115861830975622) (lf 107214463942708) (lf 882796790993518630) (lf 7895918115861830975622)) (node (lf 1107989974220161174) (lf 7822194198753371848744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 137998104985612) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 1098953083654176776) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 532511) (lf 6641584554839210524696) (lf 1099005860212703280) (lf 532511)) (node (lf 9298023808193998979228) (lf 7527091331768779194412) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892547) (lf 137998776336406) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 9076689873965052117004) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1106053) (lf 3522871) (lf 9002947933666353479692) (lf 1106053)) (node (lf 532509) (lf 8855193843688383250456) (lf 1108015258624950320) (lf 532509)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3285391) (lf 1107963581578280974) (lf 9597722763)) (node (lf 57728185999397) (lf 6346436651858344083484) (lf 9076843028238220197958) (lf 57728185999397)) (node (lf 15772262603) (lf 8265096207105371308084) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 138004682096696) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 936831191771381782) (lf 14161207443)) (node (lf 35737416622125) (lf 7084324430306089467934) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 1108019656671526939) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 1080962877555081268) (lf 1062940778772693030) (lf 1253401)) (node (lf 31339772813353) (lf 6715398561528040243240) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 936833944040112140) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 1107960283043397640) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 1153056753933271052) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 7527082313574408159256) (lf 1071965570347876408) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 131952938975276) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 137999849816102) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3416479) (lf 8560036929110215540756) (lf 112711552835717)) (node (lf 3154485291) (lf 8264925057125391384604) (lf 9076897076931306881104) (lf 3154485291)) (node (lf 114912724082829) (lf 963870381587415094) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 140750642962500) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283283) (lf 864783498371137576) (lf 747687701855387684) (lf 117110136283283)) (node (lf 7583834161) (lf 7527082316872943042590) (lf 7583834161) (lf 7583834161)) (node (lf 1098995421161226388) (lf 1130480481410842632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 9002641686692668473352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410057) (lf 112163272900684) (lf 1153035864956862502) (lf 3825410057)) (node (lf 516157) (lf 7822239234749645635624) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 9076437672385918910476) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 78069084061710) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 105563317338136) (lf 1099005860212703288) (lf 30239724216359)) (node (lf 14295867589) (lf 8855355985369596788782) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 10402332720) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 1080971123154092056) (lf 8560226080294565445652) (lf 86871016292486)) (node (lf 90673421238059478307651620) (lf 105563585773596) (lf 1153055660864077932) (lf 90673421238059478307651620)) (node (lf 44535523139655) (lf 8855392024062220468288) (lf 44535523139655) (lf 44535523139655)) (node (lf 110620845065368920025317422) (lf 1130533262801600592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309060) (lf 810742501865848876) (lf 891802890870915108) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 105563719991326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 891797947497889800) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 675614716802023432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269899) (lf 14362894422) (lf 135247849521200) (lf 1269899)) (node (lf 2056383) (lf 8855355982071061905448) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 1130533258372415502) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 7674593209172499939340) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 882783598196326414) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 9298167903037351002136) (lf 1062957271447437380) (lf 8486322024707295297670)) (node (lf 15637995717) (lf 7084369478396991160372) (lf 15637995717) (lf 15637995717)) (node (lf 13282160193960349040680) (lf 134150821412912) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3288440841) (lf 878307490923020316) (lf 936831191234248726) (lf 3288440841)) (node (lf 61026049777679) (lf 9298167905236374257692) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 8265096220299510841420) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 17181925464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615582834823) (lf 918841538044854318) (lf 8781587017975575740452) (lf 100615582834823)) (node (lf 31339772698647) (lf 8855401012569777553438) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 140747891343368) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 74772696662024) (lf 7047159865) (lf 7047159865))) (node (node (lf 122606218043535) (lf 8264843990133075312664) (lf 1098992666072973360) (lf 122606218043535)) (node (lf 8389107741) (lf 7895990184446622285868) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 76971719983116) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1062926485121859596) (lf 1597573)) (node (lf 794649) (lf 7084324427007554584600) (lf 140753461166128) (lf 794649)) (node (lf 12953575599) (lf 8855355984270085161004) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 137999715532836) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3457393) (lf 1153051256509267982) (lf 13624270987)) (node (lf 57727649128457) (lf 7527028272577902870556) (lf 1071971067906162768) (lf 57727649128457)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 891820488761327684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 878307491057238046) (lf 1071939182068957206) (lf 46731190542357)) (node (lf 4362477615) (lf 8264916051025648255006) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 8855446079352376918102) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011597586640) (lf 140754334695542) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1677910025) (lf 12080930868) (lf 140748628820006) (lf 1677910025)) (node (lf 4362543159) (lf 8264925063722461151272) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 9076870015751124008968) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 7305586271203111387150) (lf 4630683653)) (node (lf 125905692598437) (lf 98966247473176) (lf 1044949469739221048) (lf 125905692598437)) (node (lf 565315) (lf 7896026214343152943150) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 936839992360697894) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3539325) (lf 81369766428692) (lf 918828891447050372)) (node (lf 15772000427) (lf 9297969746852769595420) (lf 1099005860212703320) (lf 15772000427)) (node (lf 114912724033677) (lf 9298167919530025418806) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167116) (lf 1130531063107223622) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516071190661) (lf 954870334661230632) (lf 9002758795676143108132) (lf 99516071190661)) (node (lf 12282405043) (lf 8264952079822667284510) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254355) (lf 1130484879457419272) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 639585917098639368) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84122774184073) (lf 1080976073842098252) (lf 8781695105466144456742) (lf 84122774184073)) (node (lf 516139) (lf 9297978760649094119464) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 85221681070094) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 9076464693983683182604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 1062927584633159694) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 8855355973274968883224) (lf 1108015258624950328) (lf 88859811120682653817520134)) (node (lf 14295801989) (lf 1080959575597367342) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 108862053597232) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 734173611149213724) (lf 8707908119275567382548) (lf 783713206178758790)) (node (lf 130303739076749) (lf 9298077833243826683932) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 8855401031261475225664) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 1130534362313244752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447000599) (lf 918841537910636588) (lf 1098968476816965668) (lf 47832447000599)) (node (lf 134702322573477) (lf 9298077834343338311710) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 85221278679048) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 6125057697579801018376) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 1135039058432458864) (lf 1044942872669356080) (lf 103914386137229)) (node (lf 1400987) (lf 1080956277062484008) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1130538755930636302) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 76969572433932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 8560181040999756775438) (lf 13356032135)) (node (lf 22542605918217) (lf 6198817663272125448220) (lf 9076843027138708570180) (lf 22542605918217)) (node (lf 15637995657) (lf 7527136372163099492404) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 17180262427) (lf 16175145189) (lf 16175145189))) (node (node (lf 5436219405) (lf 963877533110681628) (lf 140747555078166) (lf 5436219405)) (node (lf 91277957943850287122137102) (lf 138548935098396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206733) (lf 123158993305676) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 1130537662458789992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118208171532435) (lf 1080971124630487086) (lf 1044925280483475492) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 123155906297886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1130484879725854732) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 1098953083654111240) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459918) (lf 7084261376612771282968) (lf 129749620555824) (lf 999903581552459918)) (node (lf 16980123837) (lf 7084360466799689891884) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 1107962482066391052) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 9003056020057410568204) (lf 1597575)) (node (lf 319523) (lf 94568200896536) (lf 891820483057057848) (lf 319523)) (node (lf 12819226783) (lf 8855392013067104190508) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020136461) (lf 3424633) (lf 9076897040647423164430) (lf 3020136461)) (node (lf 128104447402121) (lf 6715389547731715719196) (lf 8781695128555888640080) (lf 128104447402121)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 138001863344196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980840616371656237074) (lf 1080953531370700830) (lf 9076843001849941131286) (lf 83418980840616371656237074)) (node (lf 3288703017) (lf 7084333437505344225310) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 138552827412566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 630578717843881992) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346057) (lf 13087719478) (lf 1044926379994841126) (lf 48929945346057)) (node (lf 31339638497305) (lf 7084360464600666636328) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 1130534357749841932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303419248833) (lf 5534662810227242549260) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 1153003977508569102) (lf 11074084997)) (node (lf 125906229502117) (lf 8264961083723387158552) (lf 1107999865461932088) (lf 125906229502117)) (node (lf 1663171) (lf 864786791201767470) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1130531060959739942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 878296495538143256) (lf 891794094777892884) (lf 1171471)) (node (lf 1417261) (lf 8264961085922410414108) (lf 1108015258624950360) (lf 1417261)) (node (lf 130305886822541) (lf 918839882334961728) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1130534361642156102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 1080971124227833896) (lf 936838887815643172) (lf 117108525670533)) (node (lf 16308953267) (lf 8264961087021922041886) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 747682759421771784) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513849524) (lf 8781289765007005958152) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10268885128) (lf 117660831105102) (lf 107756703383600) (lf 10268885128)) (node (lf 1564861) (lf 7822284270745919422504) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 891797947900542990) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 9076473701182937939980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 140747018207246) (lf 2617434119)) (node (lf 100616656707719) (lf 1080947480969461784) (lf 891820484265033796) (lf 100616656707719)) (node (lf 12027736550504854511682) (lf 116559910174766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 10402594864) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435940877) (lf 774708756574732316) (lf 7674584207470803320854) (lf 5435940877)) (node (lf 1062944631225090188) (lf 10469621788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 123158187999296) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 140754334384208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546408279848181766) (lf 1080958479508570156) (lf 8560172045895129923620) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 1080950779504345118) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 1062934733338279944) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 9002749773083725561864) (lf 7986913369) (lf 7986913369))) (node (node (lf 846763051944411276) (lf 16913031292) (lf 1044943972181000240) (lf 846763051944411276)) (node (lf 4362575925) (lf 116559507521576) (lf 4362575925) (lf 4362575925)) (node (lf 6510321753) (lf 1130494775867523092) (lf 6510321753) (lf 6510321753)) (node (lf 3195173) (lf 1044912086343614476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 8707800029585975410702) (lf 92919001325703)) (node (lf 57727649128487) (lf 7084261378811794538524) (lf 1062958370959065158) (lf 57727649128487)) (node (lf 15638077577) (lf 9298023803242437673012) (lf 15638077577) (lf 15638077577)) (node (lf 1080992019110461608) (lf 138001863180344) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 663601) (lf 1134996726765027356) (lf 1071939182068695062) (lf 663601)) (node (lf 131404458745999) (lf 7084306415907579953182) (lf 131404458745999) (lf 131404458745999)) (node (lf 131956429430988) (lf 1008923970718318670) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782210711) (lf 13087653934) (lf 9076870031144286797860) (lf 118209782210711)) (node (lf 135801968320663) (lf 6420241649148895789096) (lf 135801968320663) (lf 135801968320663)) (node (lf 614427) (lf 85221546786828) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 74772696727560) (lf 2072701) (lf 2072701))) (node (node (lf 6509813789) (lf 8264852997332330070040) (lf 17180590128) (lf 6509813789)) (node (lf 12684992669) (lf 8855247897879028072492) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 8707745985290935238668) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1153051256375050252) (lf 1335443)) (node (lf 1466531) (lf 9297942723055982067736) (lf 1107993268392067128) (lf 1466531)) (node (lf 4362543153) (lf 117659287601196) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 140748495478820) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3187075) (lf 675621313871790100) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 8855211860285916020764) (lf 8781713142954398154832) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 918834384776822838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091621) (lf 1130533261996294212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516071190675) (lf 774711505823563816) (lf 9076897045045469675542) (lf 99516071190675)) (node (lf 7583703085) (lf 7895990176750040891422) (lf 7583703085) (lf 7583703085)) (node (lf 134704470204565) (lf 137999849668635) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 630578720528236552) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1080971125838446656) (lf 8560172046994641551398) (lf 5972893717)) (node (lf 4362543145) (lf 8264952085320225423400) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 140754333827084) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 7674485122781442850828) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 7674584203072756809742) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 7896071238244798824472) (lf 134148203937848) (lf 8412490009117514285188)) (node (lf 11953868503918561476612) (lf 8855301942174068244526) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 878307490654584856) (lf 1098959680723943444) (lf 43433863667727)) (node (lf 59926672416805) (lf 7896071240443822080028) (lf 140753998102616) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 1080969471202017344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856897071) (lf 114359611883600) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822122132367603810436) (lf 11275624488) (lf 1071946878650023972) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 7822284265248361283614) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 85221278416904) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 5534689829625983565832) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 963886881576763476) (lf 127550328602672) (lf 253979)) (node (lf 2056381) (lf 105564391079976) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 137998239465486) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 7674584201973245181964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 1044913185855307790) (lf 10134560903)) (node (lf 127005338427527) (lf 116558433779736) (lf 8560226106682844512324) (lf 127005338427527)) (node (lf 15503909063) (lf 9298167915131978907694) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 129752774836272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 401423) (lf 810737553593761820) (lf 1153012774138593302) (lf 401423)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1008918473160114252) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 138004682096728) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879251) (lf 13087637548) (lf 9002902910864219226148) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 8265096195010743402526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 1098963530357309448) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 8560036922513145774088) (lf 7986683961) (lf 7986683961))) (node (node (lf 8117414155484147122316) (lf 6420169582758764707864) (lf 114355115524144) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 9298239969427482083368) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1130512368053829652) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 1107962482066325516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10268778629) (lf 3309933) (lf 1153035863346249742) (lf 10268778629)) (node (lf 31339370061861) (lf 8264852999531353325596) (lf 140750776631366) (lf 31339370061861)) (node (lf 127556637982856) (lf 9298077846437966217268) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 16845045816) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 1153029266813255702) (lf 10134659219)) (node (lf 1071961176664260750) (lf 8855193846986918133790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 16107044942) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 140754334613612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551489900690) (lf 954862087988478004) (lf 891803990382477350) (lf 7896026205551489900690)) (node (lf 1107986125593821334) (lf 8264916056523206393896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 936823495189987336) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 794655) (lf 6715371531134182948888) (lf 1108013059601662000) (lf 794655)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 936825694213242892) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p34101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50ae4f083f725a24b6421993ff0556049422985ef0dad50a6a14942b13df08440ff89eea85750a44fb81fd148150a60fc820f041a2d02a12c46908ea11cc2198081010615f42bd94172832114c2f985ef0c6a50949cb542785aa0b7415680aca84b0a74a11c74b0e920ddc2a55421819207ba51fca3f04222982a0fd41b283a08445338a2d0e4e2972a0eca3b09ce2902a0dc20f041a331463a872719a94f569ea80e101ee414c826875520a94ee62c1857b05b60f0c9ff93b903da03fc0eb5419a5b216c43c654178b7616bc3c6541593c2504e0e081dc93c3503ca08878d8f1a0844107820913c150462e885e2a81f503c10681fd040e2762a07d40f13c207cc4f7540f83f2080c53b540d81be034c7e9540b810e02b2a04c1c7038202b2a03c5010e394c8637c847508e64c829ead3d501be501683a90730ec241eaa01c087018d4f569ea91e09f33038407680f71f31500604f92d102020082990d321272f4e1407b9395a72a4e5a9ffc21d055a00829fec64b0d994fee1b4824ea7f3103c21153f7802a182a9fac64908b710c422d5251a4a21d8c3b09240a4a349443b392bca7e7195436653f18862016c22e53ef865e0f529f6c7590eae48e29f5c21b0cae182a9f4c6d30f614f9e45087b28ff7224c3fd53e58cce09349f1c6d310e94f860768fdc90934f2c42453df905a227c3d853dd80264f6e00c80c6a7b30aac17c53d79152213e44c884ea7ab479c3aa91e8a7a7182c3b987170b2d4f463258676a79f100c210489791521da43d4c7a9112d4f362cf8778888310bc22044578862115a9e5c89f10594f262c1859509794f1e10a82268ef71dbc3bd53c581d603dc80053c381ca03cc0788fd28ef31dbc3bc53c18ede0f843bd53bb8ee64eea9dec6f90c561e0c9de86b0a77f10bc3098440a77b1e6c06692f126294eee3898596a7730aac04680c4a76f1cbc3c553b581fe04fa9d9d3ad082e0332058c0b1001202d236ac4150da94ec62db844709794ebe1f286930efd4eb60e181eca75716a4973c68d25cd4ea699e87cca74f27a40fc8a80a74b27ac9d1c1f915094e86107939f841207fc4ec478d8f1a279c1038a408f1b080c1068ac0885b16f43c641478ee21e2c3c687110c56182a0a0c1410016051a215c42d076e10aa9cec08b094e02ba9cdc019011606042a0859688c701b423153998302021c0f44463886a151c32c8462a6f7151c9bd5397a3da46fc3af91fea72b4e548de875d23e94e563b3875b238d4e4e30a8226a7231944132537b86ee4dea9c7c6250ced4e3619b83d4a32b46543ad919aa7171d9c3ae91aaa7130cbc1bd53878086050a9c2d385245a48bc3ad9236a70b4e14945875f25354e163b3875d25254e0e00c817ca11b4e0c84690870ece418a9c1d38321021d7482e53838ebe1d6c82f5381886608640228020a6ff13fc2cb44b38c5a12cc22947bf91421efa441c89f110537266e68dc90b2d20a64338828a6fb22843eb537b8e221d3a3edc0ff00820d5c0a147a58f4a1f6a049c1c70125216e443885aa6f3023c06353778caa197417d537384364dca9bad32d1b550d3e1a786330e2a1cea9b9c2650ca2197423f53718cf61b329b7c65b04c94db610d8266820b04140bd536b81fe05ea9b4c4ef0bc54b5e2da92d6a6cf0fdc0ed4841908222c44345365826e4d8e0928020a6c304840988020a6bf180439a535d85560bfa0edc5bb03b54d6e2db8522a6b310d42315357886a1974231535583824cea9a9c21b0cba099a9a8c3ed08514d3e2d884ef09794d361f78428a673070499c534b916221029a4c8270f83221c3e0487d912621f29a3c7110e654d162d884bc90034ccc2b247ad8f5a20029a1c7710f194d064508822908b197413247ab8f5621123f4c8a70fd14cfe971886a90a7214c45888a2a67b1ea442b532983824ca299dc5bf26730fb40ee53379052219c3ec533587d64c32999c8231142216296cc5bf25b14cc60b281b6a6531704994532f9046228443b532d8386071c063532b8cca47ea994c3fb03b94c9e39183e10ef94c9633d86b0a6471ffc44c88a8a643194c366531f85560bea98ec5ef0e954c6e2fd86010d994c662f785f10d994c5e329874a911f1eac447531587d6108a989c0a503b94c4610e821f07a94c3e0828020a61b0aac16c530b8912165a984c6650de521ce3b788728f5f1ebc401836e8f4f1e9c2105307818607ba982c10703d94c0e40b87fd914e1ff2980c4370872165a97fc55709f6145a972d2e50de94bf634782caa5f70cbc97cc2ab07e20f52452c76f072a1c8c210877b0f4f4b8c40b45698ede0f9434786f1111622343d787a7108222943bf85670ad14bde1f9812b25a14bd60ee81d907e6050a979c32d06dd21ce2d6877c903b04cc0dc46d58386058c0f646d3913e1f72066c6d30bf21b52065c0cb002203323fcc7ad10391e8e3d687f88bdb1e8c43985ec8fef22443fb52f1881e1e6a977c2ed11161fce45887f2a5db03fc01052eb838607ba974c4ff0a494b9e378877f25cb2234971c8a711494b8602e80c68f9322c43e452df87720dea2b4c56909a54b761f48422a5b70fc416a52d9838202a496bc3f703b94b568018fd30dbe4012969c6010be20fec2e092d103b61e3c095873883b7070409681daa5a307040ed52cf810606e2966c3110d821bca965c4870975) (ReplayFast.packedGroup 6 0x4c5a827c0ed01ee3f547eb942d209d4cee07f814293ef50a44fb81c1267650b47cccf9901da03dc9eacfd71faa413e3b08fdc9f3350f407593c51ffe1d848034a659f3250347cf80eb2091284e16d847508e601ec040808314ca284a4fac9f501c203dc82686e7209d27d69ea80df2376477c8e990e70356078c29989f4a7ab412483b86e920e94e6e66b820d14d129961e383c514ca1e34a1488c5082a105c9cd93b9810e03229cdc43328824b449dc93d50e9a174c0f580ff273600829dcc4330c6250b428f80a10042048c9dc4a65881a103c20889f723ee510453294438432510aa20c4330b7612d4229942d0be617bc3a593d4a3ef021c0624a65882227dc968843314ca02bc01084470892048c12191f727734e9439c51f7881e10348fb93d494cb10444fb92d1081e10341e08019014250b49ea8a65089a04e412191f7a7720a72532c43308a6050c31a835a94270b6c23a8473086601ec0408083142612dc05780b5281250b400d80870112108ca1491f714c950d604380aea3ef07048fb4a1388665104214878d285223140e08a1323ef16042c492d103da07bc07f80870041284e214878d038250a43878a130142021c044942d14cb07a40f793d507aa174c1b9874c942710a44629429086602bc0108447095212d45b585d327fe50d451f8a651482284c52e8557063a47daa20c43308461e34a1488c503824e64a2080af004212d4968810101fe1e841ea81e90e160bcc0645441a73207040508087285a07bc2bd878f0f394e663b8879c8ea300649cc474d8e9a17ec3a84a61a3c6479436d91e085b70b6c1f58a61285710442115305a60a5096101820f15d14c165348cd3841227aa5b5c1c3260a165a5b3c125284929865b382db07d6298423a8473086601ec040808313ee4b64a208cd3013e50ac5b5870b0c5a114c2dd92d1024a0084a21c21b05392dae5b58a6503fe27e25b5c1f9041e2daaa20d2d9038210cc0eb81dd0a3a12cc229863505b950ae04082db07d6020c5b389f725b250b4530847508e6027ca15807b274e0312a1bc21b2773196c1334b6785b6298423a847300f6020404185e90f2a1e5c5b3844725b211242d89411277227a4a1f942ba86e50aaa1fc0cb274f103c98a49e9a74e080c4f453b98e664e96388939693d327a40f989f896cf17a43cb83eb2772178ca08858b0b9e4e9496b942d280650ac5b3943714d54d76207935c96cf07e4a1b8b4d16ae2d9c26e855d287a037c8395437a86e50f406f86e320e950f68f391e10ec2477aa1bc6e501c21b84826542ba856038407b9050a857479406f9078a74b509c10193a4a84f4e94a10c1f313f54ee621985b50b5e42cc2598635284d0b6e041847305b64ee42e89419a832291ca0ec1f9168d5066106941783fa27ea9dcc5e30b6a4ee41069401840e27aa9dcca4725cf080c56342db886601ec04080830f1a50a40e092d907ee4b9c2bd94170966114c31a940105b64ee41e181eea803020421980830f1a4b6403d92e7282e114c31a84b30af60fdc0e09429013e0b541e182ab28414ffe1089363841e291a973c78d07ee4b640e088c5086607749688cd3013e008409284530c5a4b9a990c3c305a94b9e3c683f725a223140e081dd013e008407f942925ce0f0c155943ca5cf1e341fb82d494c311cc219807b0102020c53086050be24b9c990878d03824b641fb84530b760774968809f26c54c8621990b30bc627842c592d907ee4b5c04f92d126c6114a859c43321654b9e530867b0d0201ec040808307d60b5416c84230856103c2088cd3286e27da859c5af0b62114a669c09f2855298623a847300f60204041932114c210ac2f486bb08661e34a1488c503824b641fb942d28020f241e182ad27fe0aaca1f942b0af61664a0b85c103da12cc07f83610e1e4b9c669820d14ca293453384e90d1a4a8a669ca4118ea30f46698cc5283642ca973c211041e28ec522941d14362894521876f07c20c4c973540187ee4b642199401282e12cc229863505a9500632984332802105c36b4a6188e64c842f4843300f602040419419287e10ac530878d28521054a0088c5918a084410788bc918b266c10688c4a87f0f0c1dd83cf055a4ffc15585eb0f1a50a496880ff287b03240f44a6188e617a4234843300f60204041842b0f1a070496c83f703ba4b4404f942d28522984a00801f2622163c2c48549030207b2a00c1c107ee077404f92d10042500407f83d50b1207b2530c3c70f162984a1dc20f286b083466b4a61a8521e345238211118a00840928123286a29824fbd3a113ed506623993210bd211d403d8081010650ec21584330f1a505ca0c943d07ee12cc229809f0c6a0b6aa1ec4330f1a505c1fb942b09660b52a1dc433055617aca0b94190966114c2f7870f0d9d17ae1dd83c3085117a62f5857b0bd150e61e18422a86f1e5c06654358a0e174c2a4480591322012859c313022242caa19c743147150c607b91f494c3298452e8a3714ce28b42ab87270e864af2a16c4330c62114c2dd851f25a14c86990847508e650b24fbd43113ce07cc4fb543183f2080c53f542d87d6108c20786d70ca64e5aa15c63508664b64229942d284b16ec9685321a64211cc03d8081010650944f081c125b20fdc96881dd013e50aca1682d4a85f17bc367542d886618d49c0812508a5)) (q (ReplayFast.packedGroup 6 0x3f42218155290b20843e1c89f0f85520ea23942d0c8f085c32354818cf21a52a3fc5fd0bfe0082a3ec2df01914e0e218845d0a5a4e0c063547b88620db483b9459285b50b441a44b5896a12a42cb453d8a7a165aa3cc16b036d51de0289446a8eb1c541ea437186e20dd41ea54738dee2782a38c21b04c951be41a86c710ce22229fdc217009e191e32393faa8db1d7c8b5546ba5e20f52a34c2e30d8d519e21780290885519637b9370a8c74f5435754618e221e0c399545f8a8a165a9f3d3e71045517601493a4a8b71c443a45459842e1924127545785c20932a2ac4310e9e4c5c29691670c821172a29c431042e1924127845d06ca14b43a7545185be033aa27c649042e10c498b874d0c0214b4367845d05be513641a942d0499511e21886450a621172a22c52d0e9950f69a0882ea85b219c3f1541f8b0e12eaa0dc653262e180436754158ca61d4c30086d6a80b03c489b53db85c609329eac6010e654e96217861d0a1a110a2a8d403207d153e2a785850aa14e5e27f854ca5eb143c221508186da3e6283bc6450a7211723dcc0750703219c3dc437f86fe0f041c0502b806650d27f4c73306661cda7ccc2171f313f46005800702f53ec6003817c9f53085c13c824d27d201d27ccc63f00ae093a1b1c8870f890d7e1b183b906bd33262d78bf38b9e178a422c06f108929560b285d30a99293609685bb0a49060e277873c82ff060c009817e947f086401e823a94570e8c1cf8a2493eb03fc09e473d8b5e178a39bc73d0be61cda35cc01901424bd235ac6b90be21ad23f8c5b309ea1e442f347ed89de16c426247518ede16a404d93af0d260b2c224c8ab05b722443f641ef8e461c9466441ed83da295c26e8a4e83db13a42718a4883cf1e6c2f441dd903e1fc20eac20f19a5074e15382ec816b077416d846908ea11cc219807b0102020c13480b513ea1e34a1483fb07e6074c2e981d503ce112453281cf03da02840f741d5a852174c462878d077a0edc0f481d50ea203dc0758fb31ffe511c7fc47518ea203b48ef91d3288e439a3a8cfb11fa2511c7ea41d5877a0ee40e781d48893020416d80b5010601ec239847503ba27d4462878d07e6099ca14826908d2074c2e983fb077a0edc0f38a1114ca1d440e781ec84cf18d412141ef84ce11240f74a1186ee0a72224c0e1288a412c814819f149a137452a41ed810623142398081015e111c22484b704861cf40f641efa15a477c8e981ef23d1099e07b80df20e641ac83e902b03df067c2988a3e83db07bc07b80df20e641ec83b903f03da40aa0f7c1ef215a477c8f391370a22067c1a28a2a83df0384829903b209640a4a0d83450bb228b20eac58503ce021c084802083a71e341f983fb118a50a41df83bd076e10cc9d681ef03a6099c0ea8087004202bc2548b6a84cf1e3421981d90b7616fc25984530c1a18c431a8267142203b4a0f8fdc94233f4c85691df23ce478c89b8511068a0b0c5f941d3886603fc0e9808f0041099e075826683a70fcc1df83bd03a6050c4fcc5190b2d27d61f693048ad3138c18f856893c319ec367444d810e02aa178c7110e6902d60ee82db08ea11cc03d80810bd202d43ca83e9272e0bc41fec7110c621cd2178d08105e23e6205ac1dd077a0b6c234847508e601ec040808307fa503c45983fb07e611344f082430169278622693a50e6902d61de89e104d202d2226d40f0b6a18c422689e114ca4f6c97a49e185e242021fec3b7077250442e885b50b5e16cc85993ad07fa18c431a93b506bd02d605a941113c102d62da85b101692786532940f0b6a0764063801925ea147c7cc482d877a0edc2e881ee83bb0b6c234847508e601ec040808303ba20b23ebc5b30f350bc604380af0b625044a0140b58866278405a85af216612cc306863105e203b4075943c85e34f54133c0f70fae3ffc7df90031f52401c0f6c2bf033e144450841dd83ba108c206840f0822032ca0285e30b9e1d349cb41dd886607742bd85810b0616d42d890b3281e02d42fb85ef0c6a29949cb829d13ea07b41bb826705e23fa24fac415082e099a0eec5e3282250544f085cf28064b4498781dd13f227d425b942d210127e6a268a4303fa27e2459d44f117a07f4459544f83f20834486544d83f208345a1544b88260de20eec5b525a207040ee85e908661e448408631285a147c39e80a10e66048c3048020a10327dc070905fa102417a987c0ff02f93fa6060930f07a9284e8278fe714263fa2a20c5ef0be21b3a845c4e32881417e82e905f0ec24182840d0810ece1d8c8425081a1021d948455449a45e48cc36d92309f471d9c7d154058b6a16c485980b50c6250148278f9b01c23f92a02c0d301da5012a23c533032628fa9cdd3ff27355116108820f09ce28eaa20c0bd0d8241e266fc4e309d613a466f53c586a204f2827d04f20221d8c806504f8ece1d9480b4a138ec23fb24fbc9f725324a2c3b2922e844f085401582c3044d27de4fb92910ec648b24fbc7670ec248d2416c46908ea11cc2198081010609a450989f70386413ca2081d703ba16ec2df84b3285a114c3068635287a1f5e07593c51f7e3ffc7fc90030c7a085421886e9057e199c43b88751142227c3eb882d044e0894000833b08ba050c29980ff1f65413e8279441a8561e32827c1c303ba16fc827540d8e22) (q (ReplayFast.packedGroup 6 0x1934a2d514ba64e452c8938277226152762df81d8a87b50f422e549b8a46163425e54998b0e178aa4bc5d103d5451e8ae915b0ece451aa4ac489012543560f190d4a927125c220548ba65e508aa3dd4230c2600bc43b93410885514e31e845aa85b014c170863f0499508e3098666a7db50b4a2c53c5892e4efa9b7d36f27e94ef6a45864905c24dba9dbd31b27054ebe3cb842aa757174497553938c964dc29c5c5b503b14dbe41b87e504994c9e993913b04e644aa993c27b051a4492989c65704c54c1e07080f720754bf602d9452a2c74c048b152d38cb6508a7d4c04f1f5146563b793aaa29318fc9b748238c1e208a83bc64122911d461f28750916319ec9de48a7a716465244cc77525a5224e1f292fc90131b7c4044551809e1542448c05b28f510c6218907690e304049e2486f8eaa4fb210ac2152725219e3b793ae90cb1dc49db47818b7e4c4a222c76f0f01089610a82248453085411441cd837a073221ec42f087910fe217843e84a310bc22241e5837e079210bc21704a1092610b824888bb10c422e424d842e0932125c2170495218620b9306903f1dbc993477d8ede1df222cc43108b11dfe3b7877e900f207c40347c7903e1f1a42fc87110bd20f6438886e902721c441e47bb90261eea41ac867106920ee448883a8f7b22443de47ff91321ffa407c8a7101d2036453880c9073229c41c485d91622172401c8b11005212e449884a8fa7224c3e9457990c215e2431c8630af1217642e857890bf21942bc480f90be15e21dac80f0769203640683b4a9231804358548b8c92016c265845aa8db0704a45426580aa0992a30c5b52821516602d945884cf086413354078ee6501a113c61b044d4fd602d93f4885b1dc421644b3886612ca96bc1c125ad04260e281088e3b1dcc38e42638436098a246c4370919075e0e081d683b307040ec41df8382077a121c2190485090610c8240847b086411e423f843208fa130c21b04c1114e21984528d0b1dd4342478b8ee21e2a3c4c7710f110ce610f83388a1310e4284423b843208ea0f5c1c303d507c60e181f083d3070c0f4478f8ee21e3a439c3e710e545ae035916aa6a701bc9a9545785ea0332a2ac4ff0a91513e0ad8020a89b1b6436642dd86a20f5216bc2d707760b72a02c06326b120462bc83b5102221929f2c02f22c14f8e09e801901554dbe13b936ea7b719ec35752fb88264bea408c87110211f9640987e4a72321d48b34823851a208a9c1c6530e914dbe10b82e30dc64f929abd3e30ccd4bd60428009019145ae10d837726dd1ae62df86b8a2d321ac426c8a71099459e36d8666a2c310bc30992f4a1af10c486b40fd81fa45828b1d3bb0b2e041c284515980de4d5a4fcc1030b2d147628e89f8888710bc221424f842e093a8aac3f507a9452610b826505ce513289bc65313c1428e315946081fb428c07e5129804a068c03a50d78a661172851c767229140fe10b93da90af15e442b889910c13efe04585969eab01a49ac48a18c2618ec3718666913f196c3a448878cfa165a442c7830d5d208e37486668a874f9c03a453d8a8614f2405c893110920261608619093a52023eec019019d1f3e458880b076903f607e83a500ba40fc06f91368aa3085c13a9456874b50147aa43438c4619ec37b86b282330d0c289811884cb1904267845a81fb458ca028f5508de50147aa916322b2099407e9493010903f68a480fd21ae10c41348297225244dc10b805b0c92154423a866d0cea4584a41916b10460e9422e883510ce1f8ca2c824d06ca0b8ca279166874b03fc894805b226e14b4987818103c20d94a2c87dd113e1f3c40481ab083e0e9419d855b110e27d2411d149225209a48b0948322d64554324805b0862428c0178fbf08ba20bc41a88a110ce208c3f193a528b245a41b291658e221d2a7dfd16122aa428c287802f22920694894948322d6192402d9137086214b42ad876522d21c4407580df083e1d3c7df903f06ca51643ef87e50fba2284409889f104620dc3e7843f2706123c0f0940b110f07241094551806603ac7df40fd886201642a88085272211d401a916122aa428c0cc853301f9154602c946c84cb456423a80830aa206bc8a4916122aa428c13291290c92016c287802f22ca14c4443864d22d54596218845d105e228441191650885221e8a4916104ca44a4298916b0a5a1d948b491370e2209cc07580df0e9e3efc81f8365010e51522a8d14922b2020c86b939122c214cc02c8187086215448948649110d15468a490d722b24584328821b04c60b7c9c8855129214e461b28367272103f607e91658c1a4592a2ad48322d6016ca2c87e5102620dc3b280c722d2058c3889454a92700cca48cfbf01d644da422c21b10894e46894821b272114ae01a80848a4f149c2be852aa907016ca41548f87d60b4aa46c62522db1bf49e851658c3245943af916d22d61c0c3e2548b8b760762a43c6250f8b193433b4265843619443e28264910f117441a88670fc6221ca2c546d886209a414b9129042e19241b39487049d221e13991368f8b0ddca3645518a660164218876522d245b431286770db21c0c37e916522ce190433c845d106a20cc433888711121f143638157099e07842a8548987760be2a43c7e5102620dc22e853322c1055620683790772108a07ec02f0a1e) (ReplayFast.packedGroup 6 0x4ca401d95e682eb05bc0ba8020ac2713fc291561186ae57a2b07c2b105fd5836219843709751cb62ce95b08e531ca4396860a82ef10542e981772759582e2fd85ef0e715826241847b0c9e4d62b03c41502c607a2b02c5d302ca07aab01c5d302ca4eb2b00c41502e607a2affc6692bfb117c23c42cd814a077a164c2cd07520b2253bc20903fe29daafdc4110f41095e12b837eabe31dbcaf855f987f61e2aadcc5c12b71579e2e095e69fd33fa41ac55f587b20c1cafa55e98c66090a180c5c12bd10bf618083c305f957de096946caba70fccae948678b3a55bc43355f5854e0b2a42fc48510bd57ce129837eabe3217c3bf55ef825a148aaf6c169036d43563148242a07b435481e557f872a55faaf5c5b525ed57a609595e787f64b42af2c3fb265212c421642c78e460f94347877b115222ac3ff82db058d578e04a84a0abc31e6c2f242b98e461a4c22288a5114622a43e787ff0571573e2d995ce8ea30a9c1848750abbf0474aeec5070211576e1f79342abb3019c13055d7854e02fc1765089a22a078c84455d58e4213ecad5d5ab11511eb63d6876a86970f7411183990695574e09581d6aaab18bc11f47a385da1e8c26947c7881e4b721f1c3e32aaa1c9c3e388af088957463ca878b268654a631595290d65573e3ca9342ab9b16a43bf55c5812a5712ae5c06b04c157268a292090c5e08f2991d323068d571e2d79556863312842b785da858f0c6411182c707630ec41a355c58216075aae1c793085557062cd855f0bb556fe319862f0f1d56f62af8516ab770a9c18582ca888b1a4c2d48444ab730fec9a155b78b52219aadac69f273a559aad9c3fb03b556b61ec95ad102e10841d783ad05960d243ff87eaab5b1fa43fe95ac85730ec415c8346ab63121425055af8b9e179aad6c2cb07620d223d6c7ad113956ae4278516ab53096ca25469b8d461a6c30555a7881a108aad2c7690bb6226e41e889aab470cb41c48804aae30fe4ab855a184560d62acfc32f06b956762c384c0ab3719948df485f90be22b2accc7a70ef9565e12b8378ab1316d496b92d10076027c08e8020900b0f84ac447cd8812172c0a8874303ca0dbc40287ccaae316ccab855958b6a4b42ac9c0cb20a54b3626d92ccab23140c084558f84de4612428c7c710a156363fc889caae31e44ab8558b85a618bc120558986921ffc454877cab0f01dc0db558584560d6aac1c3eb2ab9560627f854aaaff1c943b4557d890a134aabdd499098155e6099835caaef019c01055758be6552aab9c4e9232955c63539342aadf22b441e85daaadb169440f556b80da4daaab4c5d10da9559e9dd87388f5f05243d75565a6460d22990d3210845558e2d287210ef955863908872aabf04e49684aeb8d262baaaaec40f0851556e2da94a4aab3161429055578b9e1792aaac3dd0b4602740e6c1130399211e2d785e48f471e8c4235553902622b2aa8c6330479553e2468596aa9b18ac39a954b8c021abaaa4c40d25b9551e020823aaa8b094c17c55438c5208f2aa0c5b5267154fe2da9412a7bf013c324807527be1172a9ec1af261d54ee3149539806e08faa9bc57d0a36458a0e8c03b028a07040e88596a5db019497655358c9209328aac7390e660cbc8aa553382020ce23eec0650fba06123fbc2ed0fee0ed2a98c543274954be012912927ce4582a57c513295d54b636c80cc90c71eac431531380ce4c4aa95c33b045154a63008738aa4f0fb421155258f9e1f9c1655523804a4a82a90c03d047d547e2e992eaaa3b1c5419c551b807610cc28f802108a602840a255198c6a011497d5517808218cc1ab8240aa2b155c22145458a8a4d62a89c635008a114aa88c02900e9493e30085f10e71481e30995109f17493c7c580f1240d544622184410b4613eca87c4a11076218a81fc643207d187e1a0861f0451524e3109492aa1b0cbc1be550b8a1e53a2a84c65d04c5541e0308084aa0b1bb4333550388824cbc333547d80ba021ca3e5501805e0cfc11454ff80ae0d9c12754fd8a2e213c2bc54fb8c660902a7cc57b0a9953de1f8930ca9eb04cc97454f382be0422a78c629047d53be9be88770ccd53b62c285e2a56f00c431092a1067e20ac3d28228a543143c221524fa56e493c9038477254153ae14194e8a8bf14fca2f52a181ee4a82a74c621278e4cdc22152fba8e2098c12092fb047d539e31a8240a9cb0fac21194e387860b62a70c635047d4b0e01b823aa49f493c9614ba986fe0d9c5d454df82560fcca6ec5bf25a1493e3b3924ea9b718fc13e824c898b013c13e9128897f12fc2bf84c4a96b1b4ca3e9459003252d29b7c64900b60b8c264936ea8fb192402d86d328fa0932989c2f52625522ea4593c4a9b318f443b887526824f2c9df84dd08b5535e02c90d6a9ab103421254d3865e0d62a68c65b04c5533e159860a8f0b1e1439b54cd8a3e114aa65c5f90d5d4c1e98380fca993104421454c78a42050aa62d31927a1530e32586230dee19daa60c5bf294952fe24a93bea97b188c33b54bb8caa4d62a5cc5af0a454ef602993bc946b06641b58535146952de2d884baa96b0d940c054b3824e04229e2c02d278952c63889382a95f187422154ada27214d48a154ab8c264522a54c2e10499529e1db8382a94b0fb496854a3882207a2a50c3310211527e287947aa64f)))) (q (q (ReplayFast.packedGroup 6 0x395c01a8dd90a1e16442c185231aee394c9e4849712de2f0a4b9c0e91a7525be1e783c5038e070c14b82fb018a035c6d54905920a35da249c1c7038603442494905807234ec238897289871c0c738409d813a24146bb84c31c9600e44b744c3920a35dc72f809d09860b0c706803712dd25ce0748e528987160c2ca843b098624146bb8e5f093a02741de83cf05b2259c4b7c0e51a7502fe05f87d892cf070454c803503963762482c09d004624146c989671d3a25bc6ab8037006a35ec70c8de901de3b1423b8ee91db6143ca75496f920a039c6c94551838e070c32485511d4d259e6c9803922d9252e9968da092874cb406a8d28920b0ef41e782d9013a241407580230b2a160c6928039006e00d42618d7f1af635c46b689431b1e11dcb168d6d1afe160c2c88d8b0a46143c6054943850608543ec882922c2362a482c0e72c45033e0e381c305ea033a481c1a11c21237632882629013202443f80bf9052110204ec3bd079e0b642ca81c5078a160c0e380bf12060864110938111ae348c01084c3120a027416096291b2a35ccb1382fb0dbe0b8c6c7867512dd02762c1859509860f3c0e083c51b263bd4a7782fb1c720b8c4b3809d11b924161de83cf05b2240c0e381c5043200842fa824303820f140e1890511b24b740fa894a920702fc1de83cf05b207141e281c7120625cc6bd962f12860bec10d80210866360cb168e3d1b2a1b7c4ac96211b1e1c246ce4e3d838258aa6c1cd7b0382236404c8d92928735ec0e381c31286360c77a82e5018a37126c1c943038e070c06781c5038e254410d8021086651426bdcd7b2c4a364a4b9c903017e0ef41e782d90b2a07141e28583038e130c219802104360bec4a28951128635ec4b98d929af70af41608e1892a3254417282e11c7925462ca858b0b0616446d382e31b9125160e381c3019d240e05f83bd079e0b642ca81c5078a160c0e381c31cbe35dc7318e0d1af60b0c26184330042086c17d8e2312860b9c249c0cf1b5502fe1de83cf05b216540e28583038e070c2498e5f1aee348c70682c31af6130426184330042086c4818e231b0609a44a282271c9e1f54324805b0da6093416f80cf12a202fc6d54d838436388c48f827108e2396a6bdce0d058607140e3962f093212747298e4b0866008410d8e2308e611c469d829f04de247a691cd771cbe0ef41e782d90b2a07140e08583038e08649c080210986392c24e894f012e23aa4b9cd731ad635c417082bf1285235e0e281c71a45124e24983bd079e0b646bd8595038a160c0e388d7057e0b046b882192702008426184351b0625ccb168d87134e132cb0f49738582071c0e282bf1ae24e042c18595098635cc1e783c5265a0be46b5897305c21a4c4b349738c0617f46b983cf077a0f142c182f91ad61b441708701268625ca691c23f043217d401048d7877a0f3c16c8d7b0926235c2c1859509864cb4691562f838a071c4a6894f004158b6b168499092a35fab16cd87093a3a4a691c3cf038a0f140e381c305f2250ca28802112a2240c691894ca8a3070c4a9894f120a348e05f8db3093a35aa46bc3bd079e0b646bd8595038a07042c181c708664e04010895111ae348c260894d09ba02646c34e0b9c1609ac1408d369c17382c13a8d349a4711c4239829f123e210e421828304ee382a421ce1704d638d2249c3bd079e0b646bd81c5038e364c71c84930042086470c82bd04d6247c4218e9d0432364c1de83cf05b216542c18d23129a13042388473053d348e0e0809911ad25162348467053d210e1de83cf05b2086470c8d93057a070446b85950b0610ec26180991299124e1de83cf05b235ec71c8d930d76071c0e18433086a3a74758802d0c92016c2498e19057a188413593c710861f52249c5f5047e124c774829922d9210e36994a91d4d124e1348e39086a3ac402d864908663a740168d23079e06ec0e083c50c2651444148835088611049e2845b08ba168c24984fb0b92203c42184d3016e0b8417c88dd013a2512a28c05b0c92071c0e187e3285a3a9e12694511b8935ee2ca81c50b06071c10d8021086617d42618d7b1b263a9c70c823f29df0a4c8b6c0e71aad3a9e0e08e99857a58b26bdc5830b2a10cc26184352c520afc30d894f1d3235fc6c180311af6363c374863d050653bc10a4d7b8b06165421984c3057e253c74c8d7f006210d46c1861b0bea36748b68d7b04d20a5c9e38d251b161f6402881ad0f713a662fa8433093a1264749962f1d323a9c8b6829701ce350ab17c2bf08661ba44ac87011d4d58a62fa843508660704b1482c12c5b253cb15c09911b158a60e281c11afe360c6b88619047e09a414982951af634946c7802900a21ba431e866710ee21ec9a08381088601d42858187034204fc6b65621877a0f3c16c8d931aee07140e38d952c4e086cb10802104d20a0c2fa823f1ae1589e6ca8d930c1e0ef41e782d91aee07141e281c71ae60bec1718943057e35c410c8021086a360c02d9148928707140e3894512860082b10c63b0c1e1b640e281c704360084333887527965882b12c2bf1ae1588e0e381c301b6031c6b55621886a360c132961fa65a35aa432c5b907ea219253bc21114ed1a6634c86a10c155876316862b0a41586e3ba867f0b2d586610e821b05f1585e2dd808f010e165c1df9412ac2b) (ReplayFast.packedGroup 6 0x240469d8d5310860a0c69a4d6d898635b414780db1b8135b626182691cb60a246b68e0c8987130c1348d6d9202210e01e88428987035c1348d6d0ca2130c6b98d668987035c6b682690986194470f8d738c4645b2261c6510c4609a414084c29adb382c7118e0d04de34ea28fc51f0ec238724d4c16b0369239e0d7808481af035c02e88e71c8e037c6d748e781ae018402e800711ce240407080df1aae394a473cda704e636aa421c62f059e08fa06bc493006609a442183c5077a108c0e281c71352008410d88e701ad26a61e283bd084624560e081c31ae5239e0e281c10b16160c0e381c308ee178c6b689a90042239c48a4d7391ce243c10388d091cf07cc0fe88e69adb07040e18a769aaf12c4a0449a98382070c478c8f103e6244a46bc0330109210e16788d68aa3001c019849281af210c72d89a91c45027606b8ec5013a355c23b8d7e813b3b6c04e8eb100a2361c74e85511c3200c42c585911ada38042a581971ae601d41408e5e9ae701c404e8d8708fe3ac474e87b30f624d049e5945d28ee3be49938efc9adb362c6e280652659248e9f39128813b361c74e85511c3200c406b8ec508d63b6c7748289013a248c0d480749247248c6f485511c32035c762846b1dd20a246c38e9d0c4200c41e98595038a07042c585910f664d049be84430452142c19d814503a235b204ec9231bd210d4024804f1c7235ac01d809c9247154470c80d71d8a11ac77482891db6361c74e952f0092012c9968dc48aa3361c74e80d71d8a35cc774847708d6355c76d8eb1005201446c789232a2e3a0c1348295035a154403a492381ae3b146b98ee908ee355c2358eb100a2361c74e80291db637a46c98269052a44a42a8ce5f1c721ec449186d30aa1364e6b98ee901ae3b1476d8d8f1b0e16442c185230c520ef4741875f1dfa193438886770e661c249a14d8f9db63be43b28e829b17036c72f4d7b8a3e35ea6c3c0d71d8a11c46bfcee91ae73b6c3b38e82924709d44918e0100ca036c6e24d71879e0ef40e081c7015a02c401e82d49ad707140e3821b00de008206bcd6b01ae364c26b83cf077a0b542ca81c10b06071c05880ab007e12ea6b5c0d71b26135c2ca81c50b06071c01e8d6b1ae237140718e5e9ae3397c02e80f51aad35ae9c084bb2811035e06b80e91aad035e06b8dc5012a35aa6b6c007013935ae02e809c9a4b183c13e86668eff16b41f3877e95e301bca844a039406388c1478e34940709d413e8e5a9247065c29993de9203124c4808d7701ca034c69d805d1b55240607880eb01be349402e8d6a8927250c6c384730926020c1de81c1078a070c211940e8927522c24983cf077a240410c821b05a6210c48f8a03057a4cb410d8d73078a58646b582e11245280e0e088d30432025c6b849019286124c4808037140603ac6b84a03928624041de83cf006e0b4c6c78af1006a124c50182bd1ad9280e6c783bd079e250c480803705a600d424981c126be01fc6bf85830b22148c6c5819f0a1e280a578c1c103862bc40f98a86a6bf0af49af4d8f9286240401b8d8f09260a0c9c98d709203522c24981c50382071c0e180210bea2404190949311ce07cc4875493920a0ef41e292dd2b4e0904a3888429203070c48081c103e623526c7d48b1b1e124c99680d51b81522e6c38477128551fe31080bf817e4f1aa28c09916f5235e01b88d6a2db1c0c33b4d87a65a361c249916d01c635aa8b6d16d1b0d25161e783c512894f2613b948a9b0f361c9c9c0eb09254d7e0e58a86a5fb192ca32516d81de124a6afcd670f06357a8b0c6510ced251617d89449deb0ef41e284229d4f4d7c3584e71899e11ac6a34e678082584271ec6fb13c1384637d93929b3b0a5433b4d95809636f24a1c94301e2124a4a1c493128634926c1c05108b935ee1ab81448927124c72d8e570ece391a4d4c2711c1925ce219843508fd25be30986151c96011470644939aee02742ca81c50b06071c249896f004210cc72589731ca612f424b8e570866392c30186230b06164473887030d5e1e0c73385210a1a26a24b9cd77038e0714249896f004210cc725802d086a393c3018905013a188c1e783bd0e0a395c6bd82d31c1a1acc310848f088220ac3dd84771a76391c028828512e535ee21a8e4f0866392c72b802d0c0e11dc69d80510cee09a414a8e471c46348ca4187b11cd61b4c9e592fc9a4709e44b9c1ad00e925be72b8d770432383401583bd079e0b4c302809d0c4625bc33a86b3091e348c72993c908ea25ca691c2191c1a11c42358e4b1c9e18846918821088125be4b78d3b1af611bc7274d7b92de34ec6bb82191c1a00ac691882108ea392ca4984771ca5348e10d8e2300b6192410c8e0d038a070c36993cb29ae11746f8852d030a0d94723826d28b125be6bb82191c1a086c71183bd079e0b4c0e0826f12cf247c04b88d2920b07140e3947e892702746bb896f04d2259c69d89050e0a188c33b83cf078a192c3288492920b25bc134809d120a188c261c4c30ced24164b389051817193c23d4967920a395c7258037006a37641de83cf05a635dc0e085830b22143c29184771ca64f2424b8967012e2b224b7c905013a188c2ca83cf077a160c4b786f70cf6302c69d803705a61acc23b84bc92df25bc69d8c0b81ca35da249c2fb092525be23b89051c96)) (q (ReplayFast.packedGroup 6 0xe9681d904104de3cba067c1c5038e033a1a1c62b28c5035e9ab824c81a314e4656404b8096034406b8d4b1a760e940718d2881af0e9402580d11a9e240406b809d079e07041e284b109860be41a18d47086a35ac2328023007600f46a18d2d1a6a02c428782b729d10d0e0688343074a0f1426196190a3e240422a87b9038a071c4b98020868702741d283cf078a130c17f86fb0cf60be402580d1120212c46a780d70c46240c23883430d5e34d46a182b7006253a42868d5e8987147c1d2804b01a2240406b809d0986154438286511206278469f890108e2350c69a821b1a52353c69d81c5038e356c1728e7112d24adc010803b1a591546261821b0a3e012c06883a51a52353c69d890101ae354c2a88d5b05ca1b8c31d89451a8e10d46b584650076350ca4f8d2c928b07140e38455099e25a401087b9807e11fa2a8c4c3013a195c71e44c38a3e012c06883a51a52353c69d80d7013a34dc17080530986351ca9a87e3106a41dca238d5b1ac61bec89b44c39a6e34ec23284c31a86356ca55846b1aa5147e480809d000e355a1d2c901013a4cb40038d570096034499680691a8e353c0328d3100ce34dc32480491a76035c04e8d4b26de435c4488d5b106e358c3f286532a6a0b7c6b68d6681a30e9424981c328060e942498551013a0344a0484b70a3e071c0e080ab056e123c6ab80d7128a02fc3dc43a58aa20274031806100ba24041d2940901a212dc98381c7038202ac15b9409091e027406880d70a3e254405fc621017d25467478e931c524ef46d940bf806202fa28fce0d1c9600c428f494b80b641da4a2ce9301c636ca3dcc0fd01c636920ddc0310c424f1a0d1c6a9015903460e081c7059e02aa025c1a3013a24046ab804b120203443dc81bb03862416033940292070a5442147b9879e0f140e182fb019606ee07a8dba8097012c32581ba8da3005c9fb451f81ae02740e081c7015a02ac24782b7059e51fc70640d18a3e394c0d180d11c9e012c06b87b90c9a1b4448247b980960f3c1e281c30f72240c6d5806703760bec06549038a3e037472947b99202147c72981c31a411b4673580dd1b56019c0328e23112237c228fc09d03460e966ab890081a3395c28f80691b560e940688d76874b147c0368df1032e0f1421a81a31ad60f3c03482f91c46013c025864f013a035c4b780750f621b4c36894731cc5068e0d183a51c9e001c28fc04b08d6147c72943a5800e124c01d81a31bb200f4706803f1c96008c06b80510f72391a0d1c007092600f401f802301ae0e940d18d8f120601444a2894b0342365403a87b90f624f2c501494b800e124c01d8da0928b036c6d747b9842a06843dc87d89207036c6db41a38096068c32881bba8ca02720d1c1a3013a012c97e8007128a036c6d341a3874a001c02580d7013a091402781bb1c2225144a881a30f621b4c81f824d0c923ad20d1c007092600ec011807501b636840d18dbc874b012c23581bb800e124c01e803b007e035c07a81ba842b1884a8041bb9d26378407e8e7b256e3afa067c219007a0082025c04b01e2396a025c90100e202740e081c7037610d410a804b004600a40138d6b1b16361c0598465059e0e92025c21503762404025894b1206364c4a584351ad6033c01f8dc0920724040dd82150096252c21a89031ad600fc6e24903920206ec10a804b129607140e38dc52702119407e8ecb1ca638bc30a89029b8b4cb46e0ce4b1b2b036c6d9494b813a362c0039408809708540dd8901013a012c00380691aae3712025c04b042a06ec4a58d939b2636549968dba9b2b0274261c3cf078a130a6c9c09d079e0f1472984c389864cb417c494b8096184c10a890101ae252c7118e53009e364c01d8dc91bb1364e6ab809c92974cb406d8da71b26240e0279148809708540dd8435120201bc6b5803b1206036c025894a920701bc99680d91b55012e02584351ad600f4037861301ae036c6c98dc10c761b8c43b887b28f64df41c0850f120601d49968d94809710d46b5803d007601bc0678da1009637167298dbb81b636ea025c0d7013a070425880b1056e371402580db1b9354bc72b4dc59b4a542c6de4da19bb2036c6d04dc1a65a364c4508daa9b2716542c585830b224cb46e44903920604441144d2181ba500c6d54215842a001c07a851f81ba4dd210ac51f1202364c04e81c1038e03d40558215266e34826c9d4091201147e0dd8435120201c404e81c1038e008c0148027004a35ac6c3862d096e114c05982cf1c2a147c6ea4d879c260a8c42141bb920203c40dd8e4e9a43123c25b93bf1c95085606b809d056e0b3c10a8e0c92df07040e38d868377014404e81c1038e361c06b809d0382071c0dd80ad0156123c25b82b7059e392c9df8e0d10561e9410a41bb8c7a348404a80d70376070401f803d12de392c7068d9301620adc10a87d50fb24f2c414845b08ba110424285c909ba481a6c9c03f1c9625bc31e80d7013a123c25884411ca62084a6c93cb2846138c22d4d8f800e4cb26c5c4b1096e3a4a6c3c0230052009c7258e0d096e0b3c0594d7f891e4efa6b6c67b0df21b3a501cda504ca386a368c643207e09341738daa898719ec32a86fb0da1035e04e82690986035c6bf88430926280c0338d6c9aff35fc72d82891c1935fe14782811c2d035e26180d704d2) (q (ReplayFast.packedGroup 6 0x189433b85fb0e693b2e2788ecaaca300d409e564f8bde1cd2a73c04529cd59363128734ac97002c0098084ac9316b4402564788da152ab22c01b001a02b2b21d55f0f4159061fa8426ac7f32c43a18d12ac7b103c698563b830a06cab1cc74323e958de33a82a4ac6b0f641655633800e04fa482c2ff120a0beab18c011000e02bab17c01d001e02aab16d16105f558ae1fa872f0b721e3ab14c45102764d6ab13c039097d58961f9812b2a42574a77cc5fb0ced0e361c68ef919310e3666b838d14d1588e2c08e4ea92b0ac4050949485770aec3bd5619ac323012b10c2fb05fa0ac4970561f8c0217e43a74cbd888e4d6a44eccbd21ae32e2403c8071139586618b8bb89127087410d82fa88930f9418f868f112611243bd5617a38244c41618fceac23031cb0c55f986b255dc11f55cf8c5e1ac2ae6c5f90d6154d6a9a82fc82e705cc0b68020ab7b56a403582f89c8f1dcc72355a985fe0be432b9470a6ff16dc9bf559d800e0322acdc00901094cf62088f2e859b16fc1f982cc8d7b1c4498e8732826b0fcc09a86bc8a774cf429d5521aaee54841ac55979146558aabbc3590c660d722bac839109a127c2ba8514a66f105499b4e5f9cbe55dc61e558f81361a4c1645589853a0a94030936cab0b00d409f555f8b7a557aabbc30f06123012aafc6a50f1d5516328936caa7b0174042553b8b6e12eaa9bc74309f6155c0a8853aaa6b196c3a5552f88224b72a8dc2872309518ea31837c940b163c2c0852285130a2489d958f1ed10a26502827d05124492a82c6690e150e761ce95051771542e02e806105f13b160b395a894833b145dc83a314812e3e5c78bb9061a30f2502cf5104e23d6211ac3f1046a2812a84c5fd0c061b32a82c391074628daa02c64d280a1d2aa80c587013e024aa77c28b051e09d48cb54eb853a1c0c21554e9865e0de2a70c3252b35536e27484a08347068c16954d9a75a019497554cf87e204d405181d6a99b021446b803503ad52be9dc81e8a9574f5c3bc54a9a93e35041468d54a93f34f472482911cb9524e3a191c6a9171ccc1ad547f80be05eaa39c0830535519605c81512069518e32d806704c5513e326874aa87b01749dc542d9fa2017c04254058be619da9fbc6c119f94f9e3b186f2a5eb017497a53c780be06029c9c25d05f54dd603094d0a6bf0bfc17c865726af0184a3851efa3e247b436d91eea66f05ccacb4bab882e4be211bc6a3046d281605182d2873b28141ce838d1755281651b838b14094bf619880ff06b14b961ed877ca56f05940da52a18d0e0b2a35ec23106b10aa615486bd05d910b6352842ca4a315f42a5411b80ba01940d9411782d211842a740038236000c08b523f893a4862903c57b2b3945260b0944ea26f056cac85129838a0cc497c4eb181863ac286bd5b72aa63842166c135059941de11a940aa06747dc00394349e5f4bac0438e2e9e5b1ccc1ae4f2b824604d40104efd813220ec7054ef987420e3c51b4ee9873e0e3c5d54edb8b6e385a70ac6751c293b2e22384be9d8b0e7c1d08a049c2316a43498e109d7f12247174e63871e2cda1e7c3c907760f3c7314eb587920eec1ad4eb18182008274ec08305493a4e08f80209d1f4eb45b581808e3b0ccc38e4e83808208fa73dc331004133167008cc49b0f16fc1f98d870f024b4443086b902460082738c32106362dfa735c2fb1ca60bfa727d2d11c9e504a731d311299e0f5272fc30f06362fa272dc03d0899395e034847e9ca7019ca384e4f807602ba725d41325a200eca1a4e4786660f5271ec4331c7310d423c4e358be617bc3a742af87aa4c44157860a9c5f4eb49758e2980ca0322711c03f08a5387e00c8180971f0c841878b8e9c3b1c5c3054e1b8906501423c4e1980c2098266fc4f719be47aa70bc447097538561298e1381060a8a708c09b1c171374ad84dd98d263762054c3f701520b62700c3f31b0d280e1f8822b14060d826f8c68d09d24b946f4c68d2b9937866ad823f006e120a6ecc09b059537562508dc990261fba6e2c3f325a1370611582a4846f0fc411b82ab05a91b2636486cb0c1536f62c695369b7718c4a8d4d258c7e34926dbc1c12c2d348e0278d229b67166cade4daf8c7a541235cc0090d7136ae27f95ee8e5b136439642c787320b1a6d3c3f12b09369601894e89b4300bc9504d9580a652a26b6c6531ad9364e02d95349b1f00bca5745458caa15126c5c05f2a7911161f284449b0f16ecaaf4d7784ee50b2218c059086135ae20893aa914b0f6c4524d67899e1b7c32082e50cf21b1a6b1d2510eaa1d743ad923e8f0307043c04861838621826afc3ed03b52546317895082030d4408047b98c621ee26adc04529c1355e1f795ce9aa71704afc4d4f853254ea133c04504cd352e208960287630ec41624d478ba217926a1d4132c2a02ba69fc253289534ee1fb95889a6f0fcc0ed4d3586224f3a698c793269934b62e887970bcd34862099544995b058c20a837894070f241dc822b05a9278617d82ff010e55da4b9c3db2ac525be29890328d5b1ab42164951807a0b3c12149458052184c31e894500ea1ecc3d893412796110c2ab8d82928b18f401486130ac21574a1e84428d8b19e4362410182025472481c04f29b51ee602194cc8aa300c431084428a3f017c07f81af0301130e796826b1e55) (ReplayFast.packedGroup 6 0x18c422956f181e6038479d56ef9f06036483e56ed80d64c3a20cc41907a95bae008800701555ba632e860a9c4712dc71156e7a2d61522b72c2b50d095b8e1848c08adc30c3c18d8becadbf0f041db835aadbb006400580aeadb7040c09f4f5d84d60a047ae56d984325b6283bc3f105aa41dc16c549f8b821e3a494c929293d52ce0058331024e57e2a54c50329651cae199872a925352a4145828f1d012496494830f12493da621c86070bfa1d2c2a44f2b9e564b427afcf5f1ed15b6610e82d4adaf18bc35b56d58d0e012ab69d423265e4efaa03c507280d5b460b594e8ad9f0afc15e9002a9df170499480871a854f5631593d50d6d4f0e3a19110959316842ce859b15914d362ad855f16b9249e48f831b124d3de62ad855f1a053c5e9a693c301da03dc78b4f5fa9de3d7c13b828d1eb53d7ea778f5f04e63de22dec5bd09755b3607b80f11efd5b2e2df84baad9304cc96756c384325b0a538c09914e152ce19894b2a9e717dc30286b6a80f0cc4a79472b8e56501ab63c13302760212b62c009000e0312157c3f1055d48fe91f92309d2700ec74956c384360a6a711c62d1c453fa61f88fe886c300d41b04a5b8ac6296ab60c09b012e29e252dc55b0abe296a4ffc9ff071e2802b5fc1af27595ad6b5696b4ad7b151c9d64f699ed245ec8c282911eb13da6b5e8f6904f63d8ab5ec27d04f246fab5dc1650a955ae6032806729d15ace1848c3aad0f5a1cb5956b787e6070473dd3111cf60f52b5acb0706122c5ab59d6b3061a0c245bc56b397ca0c5c5c456b18bf617bc399548b8432087ca4556afad5e0c3c1908af2ad5f2c5c1868af6a91718242fb948aad5b0c6c1878b02ad4b08440ff8af6ad3b09dc6c95697a3060d9c874557786ba1c44796d5771e595a1e18d830f06422dda70fc0111c3d07962e5815103c959be30385f50e7159862028b6eac931c8cb24565983fa2cbaaf8c16704b60dfaae4cbb903fa2bf2ad6c7372b36484a51fca3f2a8e075a992c62326494fa648193e9098956763198734ab37566cb438c8eab371c8cb524dab8b7636aa2b8c6bf0ae2182aab9c267048618bc25d552580ee47daa17c0a30252075a9a6d3c31e3a03ac7b24ed59daa03b40798f189dab3f940728f749ce70174acd80c69cdf0024ace4e1d8012001c0634cdf806e02123e4c01900260312356d3011c3a165a2b8c6d1003a03121efcaad040e31d21dacae7040e335219cc71906710cf61c4925285d3346476a82e90d5a10ac66f8cd685d33b549a695e72c2a354c1fd81c10ee2272c4e68d19184a0c7ca178a69023a0ba466b81fd16de0f7c66b8c25060232441ee95e71aa6399c9948095021656e4343871f1a323184b3082a72b760b6c1ee95ad1ce639bc8a2833d07690ba66128ed5269a346418f942f14d20c0464883dd26520254af3810b2b721a1c6a9871f07f65354b4a8cb116de0cb40df969727f2318415395bb017254943f387eb0ae21f243f987ff03ca0ba41b38348a85f08340fc8cd72d162dba9a6ced515d207cc1038b6f19ae10449a64ed59a32346c2158cd7040e08340fe83db064e2ba45348b6f285e4b649b38cef1a0e13a42d4868d2ae64fdc63084172c0633f427b8d13090a172476a84fb2be150be2158cd703fa2dbc1068a69040e2ba468c83271a362734612868f285e33f486b8cef29be3244ae496592cde2292a17cd1b1a3230943478c61241250bc9fb920e99bf0c9c66f43dfad56105cb4e810103d20f541589148839b0f7c0e656ababce0474b4e9606ad53088c5dc41cd8b4e0732b53c2611c3201ac0d85659ac0e5a9c70548058e4e042c40241d98b7e04a40ec4ac182ba596253fcac1040e07f453f4ac1958207cc5a056a7843e0ee419a87811d612a9e59081f3154d57266488bdd184a088c68c95c91a3559ee086967aad4b1c8464355c98d1e5722b49c68f2d250b9e173918ead470f5c1a456a18d1e22920ecc0a503b15a7e1eb83d917e95a76b0a8eb0ad374ca4b0a8d43286a583ab4cc5050b2d4f4e32c93d29d7f161c75f5697881232c2b4ac3ed29915a4e391877a81531aa405456918ffa0d22b47c0090032050ab46d5e72c2a050ab45c3fb299150be992867b285d1ab61fc86acac23006c00a9610a6b70fe41ea4e0b84a632b2117c22f0539220631786ae8d7f006c00a80c48cc71afc33186f28ed31d0c2ab8768901b006400980c88fcb1f9444047f5aaa6382a3d1d35b07fa14922b9c2ed0f461fd42b9880cad1317c439a56878e4a3412b42c03b02791c6e38d85070671598eb42966318e95a161ca838919310d1e1968346ad07094c209931ead03105c2ff86050d9a224ab3fd07f23d6036c7c2567d8bfe181436655838032002c0564157803202b20a9c7992b0500160ab800502a559ee0888adaacf30f846f444d3890a13742695669acd23182b3bc22d014e0b5ab3ac033015959ce19a837cace310441f58428acdf1004658566d87762412af4c29d2bd20a8ab35c64f0c1559a69fb8d18accf19d42238482accb0ee41be557f8aae55fab31c38f18d559862018cd6acbf1c44b05874aacbb1044698565b9a420f2469f53e380764f8ab2cc3351a7d57a601b95e8acaf058c0aa4ea78c563a9aa31d60702c6518c65642ef85a618bc1774efd9dfa22aab2ac62904810bbe01b824085d70bbc1d782eaaca7))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c2c0821927320bec776846d0c860b8c125826506d24f4c77842659dda3a6c76c8e5d0b02163c31786331dd63bbc290850d0dbe1c2c62a424d8eea015ca7f8367207e18e412497151dd908ce50c86d3052609a43ba83c7079a5cb43678877268208cc1bc82650c7e35dc12687730b12163c6fa8da31bfa01741948e090fb637e42a5805b0ea640fc3298e048fb71dd42c983d30b12160410c84350cb24f4c30b862f0c6637dc7018e07087a11b46fd43299bfa16242c7873f06d2520c2a6824b1bf20b8ca5d8e04849b015ca7f9081049a40fc7438e8b05be5caa132c293079a0f1c119837914325cb49e583d10ee616246f787db1ada38b402c843108ba390c29687530ca60bec1328da9275a032a119c26905265cb4367887726820ca431c863f046635b2194c26914325cb4369877306521fec6bb824f06ca191c43c86590a8e1d4a43cd3cb04d21b4c81f824f06ca093416f874d0eea14b422e88788c8f09a450c86d3207e4f2c3238e8b1d0e4e6473c94471cfd191e1348a190da640fc3238dcf1e0a4e6475d808327964fc4296826929691fee194829314325cb49e587db1c5a117429688a72e621fea453c3d10b120f1c17d82651b525ce406547fb85265c8a3edc2931c4e09a4b9686cf10ee4d043ed972084670a4c21a80370eea1dcc2c0858f0432185c3058e2b0c6608cc7208d8f1bae06bc07f94c68fb710d43ba859307a616242c082190cb24f4c30b8e3308da18bc3198e2b1c6238ec21e8e408653229c23188a7000209a4149972d0d9e21dc9a087750652016c3ed87fb05c621e6b958eb68ff7016cb9383bf078e108c20f973503563ab23edc3d1078e0bec32986171d22184c2218ead0a164f949d28ddf1d7206bc3ed432985265c9c453800104d25cb436788790ff621dc9a0877507a20f1c71680551b525cec16f82fb0ca6185c71593bf091e107ca26832901d60adc8158d74ae7738b402a8da9019616241e3973981d63cbc6ba57358106286a453c293114e5c9cb90805b0eba3aeab93ce7900b6389a453c2932e6a5c9c4535399878e10d414c87750ee60efc2c4858104321954366860b08da18bc38784230bc64e62b93d7272e6f5ccc745572786d25c9ab9ac3cd078e0a4c1bd826914321b4cb9b824b2e6a389ab9bc2932e5a1dd416f97331c860b8c78286550dad5cd671985890b02020c2368e310bc617640d58a36ae671d743ad8e7e94330a6450c8e5d2e5b39243b38e58943321d44108293053209a43678e811c6e2864757972d29063b62b96c299052609a443a86cf1c6e208450c8eaf0c92016c778972d049a1f8c41a93f10a5a5cccb98c6532e615cce71b83d1078e0bec776894b1b860174064808701d63642b98c7730e915cbe2f78748ae5b0a6477882931c6e1dd416f82e31dda5cae32986d68c2f1dd43b98219086618d4305443d8c2e143424a843c94330a643ba859307a616242c08219086a11a474d8a191de24f4c306862f0c663b647758eef0a1a10f424a846d1d85286614c8293086a3a043ba8773078e0f3410c873f06f6286430586330eb23bbab8ac2df0dad286671b836907a20f1c32a82fb1dda0b8c22f8083185e286476c8535034a37fc28f8de68d9f1dd42c983d30b12160410c86cf086a54b431a93d32e3d54b63ba952d1c4e39dc31f88a128463a1c36c93f2aa5b10d43ba85930ee60f4c2c48581043254b49e9860b0caa5c54b92c75d1d495c56450875d1e095a7677b88a11d3d54b631786332a5a18fc3b18e40aa5b208c6d7c7631df51b3e3ba97152e4a35b436782df1b5e54b471597212846194ca26552dae2e1dccb4e87e3106a4fc4296952d0eba4e0c752552da8461d9c3ae86d9276e3b926d7cd6d0eea1dc473c8e770c26508c6d786d90dd24c6473e8e8d1d0a1e6427786ae8d9f35b43678e772a5a508a6b6c63d0c7e38b2367c77510465ca432986cf0db2508c74f8d6d1d515ca63ae97278ece3b92b92c7750ee6086421986350c16194cb8f57239c4e5c863ae8e42ae3f5c6cb8ec7670eb63a2ab8dce7f0eba3b92b8ad7152e3339e4b8bc7671d595c56b8a8e870ece3b7ab8ac8a12e2639dc3b38e96ae275c4c9b797170ece5c52b8bc4731cf95c562398ec0ae27389c3b38e3284cb4f2c3698d771c7e09947164dbf9c6639646bb8dbeae2313bca89561d87de5872b87c27700b6035a029c05304ee0b8406b570d87da075a06bc63f01ad5c2e2e8841127595a96014861908855726b5295c887970f2c1e283788a2314445ce518f84da463ab84c3650da651629f8c64927e15c1e14c8842901312740168808ae0b03f491a8345868a42e260bcc170d2633a2b81c5cf2b01098e0308262ac67004cb19442787d25b7c2134b838d222e0ab0ec7950f1555e62da81dea5d316bc9744887ac3a1abc3ba8886a5cb0fbc3ca8428912f0cbcabc477d912e4b921d5c55f0e4216a43b784fb0b8a5704434886b109a4b8c28a877d0ef20eac248885cae030facad356ff863a1082b7ec3ef0f2610b2b7dc385084156aeab687272b5554de2e59536abdf16ecaf7494580a2251235cc1c10d71079620481e4a26f048489b56f98b5e351a2a2c06d0a890ae61f282b8aba316ccae854b580ca52d24f0c89313c10ec61ee83b0975305245d456f787ca1df2b7ac019027d501e08f94069ecb3d941379180ade7) (ReplayFast.packedGroup 6 0x36be31480d10eea1dcc10c8efb1cc236bc30586510c9638ec9b78ef69b5f24bc2868edc9afb125c24a80d12a2e35f4068951710863a146d78eea9afb35f46cc87631b21377678084c9178136c60688265128a2f2a6b7c2651bc635bc4a280d1179535be0688495092e37ac4218d6e9b431d846d84d839ab20a3c730426594ee360c1328da11dde1d947404da19b42360c6d8c7671d1136863b08d83985e360c3b18e7e9b07099476c4d77ac96050a617cee114ef18cc53b4bdd89ea2f724b5c7710f3124963aa8a771dc10996314826514ee249477087591cfd2496132875704ca18a453b875f1d110996617862908aa03442c0858f043229dc2908265124a25ac7368f8b1086039c6cd496b8eea0f443b98589078e163c32692d30c1619dc38286ff0e123b7477d82fb12d5099622a87730b12163c7268ea50c9a4b4c1328e2a924b163c2c0862914ee1484617845501a21dd41e88773077e16241e382191aee1934969860b0cee1bfc38482fb084a24944b58e411cd2099613a8264924b39647198275124925ae286892f12d61d9418691c89aef1a1c2c785810c5229dc2908c2f01a239b47728f0b0a1a36843258d830dbe35da6d0c6770e123c3a6c1c6690ca22f4c13a8e429af709e49fd4d7781a23a8476f8ef71e0a00a430c9477105e4d049d28da11ac33c04a8b8dec9a5f37aca8b8efa98ab391413a8e74985f11dc31480d11bea30bc6b086770c9a35443ab8d64985f18a453bc0d10ee61dc4a8b8a050e65251606885930b0212f442184ba8fc70b94627469585c62e4214ac75d1ced08ce33c86db0d29068610c86291bdd034606881a11ca203c411940d18466034414a82190ff618cc3f180f1129520de3ba86d90db61b3473248239d121d8473f47fb8eea1dcc21a96e884670684068829504661dd43b982191aaa35046a484350cba208c30546478eea1dc4ae786af059e123c693802d277d06860d082330c8e351406882951aaa18f46a082690ee61dc441b87631ac235a4ace873306ae1fec2858d2f0db251ea41bc0d1052a08cc0d08d551a82208e3198d768c8f034414a8233034235546a086170cb63152118c7011de50686068829504623a040d0863308633bbc3b28ed88343034414a82311d02014422a87730b12163c2188e9b03423bbc3ac92d31de1068601480d1052a3a0413487750ee61dc4ace873304560d5c2858de7034201d43d993412d4a10fc775848f0d6d10c606882951d02185c32d86471de108c606882310c2e196cb9480d10462185c32d9736846318f41348df90862392473b8e89104608c41158837185e508a41bc02910ee4d049df848f01ce036c6be94351b6110c66fc826908622514770805104d21dcc3b8863310460d5c41b95110f664d04399850b14ed20de4a28d7a90471dcc3b8959c886310c40d68e96886337e47518e4d0c7a014413488230862360a411c837106a1eec43d807501ca208c0128d811d3e37741ab8950886314b406884311bee5c943b9865b06ee1d4a218c52d0ee610c444f8ea49bf31d8c0788e48985f1b646174a7f9d461d8474b4a778c26519a4a5ce690ec23962453c7b1279651149f847e381e23972335ce37009e3974776903f0fc620d432184651db23abca6b866b1bfd21e671b8e5d0eea0f441e382f91b861b5c9de86551d5d19ae71b8e5d07a20f1c17d8eed1296370c03280e727723642132c7730e921d2c29683650cd5034606882330545034633682190c5237bc1328a7701a21dd43b986170c1621e47488029114d28663848ebc914f09a43b988a70e921d2c0b58ead035a2332453ce2d1d764fec3f183811a463ab243cc8a714320f341e3837b10f219d43fd8e4494330f441e38e6d1c8619d4a8482fb14fe3c12453c2690ee60efc1e387710e921d2c29683650cd619d43678e448cd74fb49f842658cd629dc11982191aaa18a41328d391a7a0f441e383cd0c9a192c1bd8d6505f6229c6ae42658eea1dcc3058d3d1a721dd450c867504c937d63848d689bdf1dd43b984352cd5368e3ba859307a616242c08ea51d2210d49e945438a86519a6cac7670ec63b826c9c7730ee21cca6c7c1ad1af706846f24d778ec635826bac0451af531563ae8d64985f1fec7464a7784660a8c10c86290cda3924713877507a21dcc1e3860b14ee0bec7438a7f85c625da53bd5090dfa3a3250cc3d1078e1aec17182fb12ed19ae11986610545191e3af8ed886531dd49f942658d9a3572068c3cd078e0de411985890b1e0a8c19486470cd6192c327855301a21fec78740d1878e0f341bc826501a20f441e382fb1ca238b475b88a786d20b8c61940d187a20f1c17d88a71bde0dac06848a786d2229c7028c3305c637ca453c36901a109961e883c705f60f341bc8e491c4e37d473c8e8706da14e4132464784320f341e3837904660a8c31483290eea1dcc30582a3086a0f341e3837904d219d432387fb1c8a3c3c43cc369132d1fee1df87db878e1dc4367c4230f35191e7138df51cf2224474543298ee6513a132c2e3185d0936769875d1cf9092e53b8a7e84670a64119824d04963aba126c233053209a450c86d31d020a4c71b8e5d049a37fc9e5805b0c92364ca2c93f1207e365416f83650c8e14b4a0a8eec84970a6414982331cba11a421a826914321b4c7408e370eea0f442c983d30b12)) (q (ReplayFast.packedGroup 6 0x34406d842f8d8a0b7c1718af11a71036e4508875110621dc9a0842f049a00b431d80230db619e4307805501a21db401493bf0922126c06d893d17c21b1436185ed17ba0b7c17185c709a213f45788d1f10c5039e3fd8dd6805b0154748802d114221dc9a080551d22034475680e727ca545c6ef40e79d5a39e474883bf078e16042c78eb90a42108c286841f176d00b602a8264804701540118e911d6639440738eaf005a09961468e78805b03444218d85005a039c7578e5104ca3adc450887726824efc247880b0e0e3af2132c7710df6202c27787991d79039e72880d11086361423b80e71a91008e06881a100463bac4218d911cba039c11cc46d1aa9008e21a87750ee6086401186550c161b3431787011dfd008e10c802304721fec317846d1b0508e611c8e2504fa11b469e423984ee0a3c2368d38804720d411c86470eea1dc40118ef72b9e13c42944023914221dc9a0826501a2555429480231afd20d602a82191d3e18bc14ac2951b4508e610c82390c8e5a7431787fb2a59191e21a87750b260f4c2c485810432398431793d32e6639b211cc0d110ee4d0411c8e61108635e401693bf091e202c3838e74847321dc9a080d104723bdc4218d97005a3b7c9f293a51ac108e643b93410c2608e423682650c5e202c323848f00521102132c0d11dba4f943b08d2e847310d43ba85930ee60f4c2c48581043208e432c93d30d3618cc77d87611db908e643a86d304ca10d406883d10ee60efc2c483c70b1e0864578865d108a01bc3fd869b04724d6416c89e102e21532132c2650e0e38ec23682e312063562132ce4505c6240c2368d68849b015475581a11d86099402a8eab03423b0c21a87750b260f4c2c48581043218cc9e9824c8a531dd43b896d684cb3b443b08ec080ab01541328529106a3b0c72a828d1cf920d61328055128a18a46d8862900aa14a413287750ee6086441a860b0ca238c472a82731cf920d6068800f29e2015413288350a5225141e883bf05b239f472a80d10c52003c120801707a20f1c14582731a9a38c443c82ff11b920d602a8265106a1bf476b48358eea4ff202ac52904ca251406887750ee6086402a88350c52192c368860b001e53c412088890d9a003c1e883bf0b021bf416c8e7501c6374c9898c551ad2235c97b940a91131dd43b886f70d5d22063ba83d1078e1b34066865705f120d6132845508f11a266e18dad04ee36a202ac0d10d12015477b88431b2e03bc73240558d1201546ae80f51cc9015602a84950d0e20d43448265128a1c2c01b86d901a21dd41e88773077e08643148d4f2caa19142658dcd05b221e602e803701a21604a0592f719bd20d6344826500aa25144058ef7092a39943758cf08d1309944a2805508aa1a2423c480b8eea1dc444046c79b2203bc72e468989921dd43b982190c521a244de860a8d1318a426487750ee2194433486af0d8e0f441e382fb0d111b1e24a86dd19c11a2671d8e610dca0b8c627405584ca25143ba877110f23a6c31480551d3e1abc3818ea880ab21e474d82651d2a1dd402a86d90dba4ff4750405584ca3a543638ea109921b1c750864104ca015443c8e9b0c523a544a280d10eea1dcc10c86450d1212644448d81106a021c9fa845b1c56012402880590ca2394c6a28df719be058c06346c780aa1a1c06888791d3618a410c87730eea192c305800f048208fc9898e2b0da214a4132894507a2160472682751a8a337c97b90768d1321e474d862904ca251406887750ee608643228e4d0d1218e432586511d4238ac33c94688d131dd43b987710c161b444dd89b90d123aa437e8ea10c821b1c16f82e311ba38aa322cce1134e19a4305405590f23a6c1328e951b6a132c02a88311016393202ac0550ee6116c22c86390c8a14b43a48ea490171dd44058d671d42192c36686fd1d5121e62948e4d051a39da294c2650a523a5407b8e4c8a5309944a280d11afa2f2c43c86291afa35bc0858265128a034410c8529140a364a294c10b0eea1dcc2c087710b1e14a476885131bc62f54497868d0c1619a45e948799afa35bc017810b04ca251406885810ee2163c43c86330a52367c31e8daf1da2144c5ea8bc30d1a51ea6d7d4bf265e379a6cfcec31dde12542898bc290f335f4132894501a221e45e58ec290f321e46be8265128a03446cf84950dce2f1a6cfc63d1afa35bc13287730ee239543748ddc90f335f430c8d6f005e09943b987710db221e431e866728f621dc2858513268252fc6d748798db235f430c86871ade00bc132894508aa03443ba83d10ee60efc7618495125a110423e8821104a00dc43e823f056e520477693eb05b221e4a3e8e369afb35bc13289450eea1dcc3b88d7d1d8e18bc35786d91b3e3b0c31e8ddda8f6142c2898daf8e663b426beca7704ca11546be866108f135f66b7810b140a09944a2845501a237746be8513125e11e46d780d10eea1dcc3b88219108618bc6c8860b0cd21aba6eec0d1092e2f0c2898efb1bba530c7774de78c7a1b9ca114d7d81a23bec4218d98979712545e54d6f81a235bca8b858f0b0214846be4db18eea1dc46cf86ae9afb35f46d88d6e9bc72f243908bc29b63099406895171da239f43b28ec09b3f1c0c76b4d7d81a235bca8b8265128a1dd43b88db1092a125c6be86291b5e210c35787031b3d) (q (ReplayFast.packedGroup 6 0x14c69c865d27d635243858d5d05fe01bc3f14023805a03440008d5b0d0e0f441df82d90c2e08c40118657008a220436c81591b723abc7288e2d0c1e014a0acc02301a200046ad868707a20efc16c804511021b6430b86530cae00b431c8159099636a46e78dc30d12016c307866710ea1b4c9e594471b7d056600086170046194c32b80d11ab61a1c1e883bf05b208c402283c707a20be426b83bf0b1216042c78f2f0a92178c0d080f702b106866c5842325a2092a0acc3c7079a0e0c72c8e251cda37cc298836d194d008e06880011ab61a1c1e883bf05b200b426b83c700461c2c0d0804505fe01bc6278bcf061a03846d6404581a20004a73804508660f342c7821902b1068611881a11d6d08c62348000834300b426b86870e16008c06880011ab60f441df82d908d23abc72881a104ca2f3a0d0c00108d20344a73804508660f342c78219099a36e40acc05d010e500c042938122923a4c084402d800203cc30b86390cc206843258651005a11d402a406f899613246e640559a9234f46ae8d390cf21324171946f27e900b637586dd1cba192c73240238dce1b747764001805a068400080710046135c241402d800201c401184d708fa000402a8e910052008c26b894501a2086431481591d66186424a8441104a21f401682b700de3adc11886d927a101be36e9480805b0154748802302b23acc24a80010052186422088210da618a406887750ee60864a78800f0c1619343288ebb1c5a35ec73c40018046135c4a2805501a21dd41e88773077e0864000862903423a446a480371a9e595401681591d660b6424a82311d6e191443c806e84631dd43b9864b0c1626bc37e8ebc82b301540d0802309ae251440587031d7900b602a80010342394401184d7128a1b64375880b1d650006000802c80df13346dc402d80aa03440118e911d5e00b47598e51092a135c4a283bf078e39e41468230805b0154748802309ae251406888431016361472886d9278a4d0443b80d51b7200b49898eb704ca2282016ce2d1ada4f22000c001005a10d401184d7128a1dcc10c8a7700de1d843ad8efb1e16202c29486590d3501be21a87750b260f4c2c4858104323b74770862f0eaa4f4c772402d8002008c0688eeb10861b1a000c4350046135c4a287750ee616042c78219005a000474d8eed092a195430586331dde3b64290850d1db2135c2c485810bc61764673400180023a8410c87730eea10d432a849b0c15000610c80010ff618cc011849500de39a410c87fb0c663b8401184d7128a03442c485810bc617645e2828d1d1101be10c80010ff618cc2c785810a42008c24a84d7128a03440ac850d1cb20efc1e3806f1cfe08c6211841f176505660688bc30ec201be72c828d1cfd000601184950dce1a1c21a84d7128a03443ba8773043201bc32a860b0c66000472087611c65000600082771295000631f86550dce183c3ba866710ee4d04a5f80012e2a035a037ce3f1cca1c2c13b8bc6805b008c0168d45092a1b7435d868709ae2514068870b12522f1a016c0230dba1aec343843509ae251406883bf0b02086401b8063005a183c0ac870b04621254404824d047201bc6c686330ec23662126cbc70d760f441e382ff15e2311c17286888463183c03186dd0d7610d41e883bf078e1604118823905fe36d457880531c5508e6043940b010a008408e92d084631a1c1e883bf05b2360424c82c1181d056601186dd0d761a1c26b89451c9a1c2c24a8cf080df015410c8295006e034411f82b70b1210d410c85810eea164c1e993d30c1e008c24a823310fe20a49e28d9b0eb62492016c0230dba1a1c74d84951cba3a6c35d802309ae25142c0858f0e163b6401686331dde14842868ce8805b008c26b89450d7603441e382190ff6378471b931f05c6311a011c055049a00b4011806f04723aba037c1a108ee3522011c02d049a015403780231d5d036e38486768047015473c8ead004619343af8eba8047015473c8629004603443ba87730432182c06d8e51143224dc36f86cd1d6d036e02a828b1ca101be0d0802d01b63bb474d8029049a008c30c843501a20f441e382191cba20246c8803d04622bc432e884500de1fec17f89e126b20d94319940301f614b40b88eef03c237fc76c804d02b25214a2e42319d0239747768e370c860b8c7d481ad1db1036e01681a1049a1dd432a82310d9900b61268055005a036c7488ea106521c0475440db805a093406d828e885f017c473428f80aa5c643ba846d1aba195436687011ad1036e06d807101cf198423f40db886a00b412687750ee6086406d86390c1618cc6d08e7f0ec630ba06dc66100e224a4011860f01b64d0443b86670dd220dc32c939481b703c421a87750ee608647328e590caa517430586331cd100b612680230c1e198436d863b005a036c1478e4d1a7a39244948029085e199c9a0887b070239643b093e51a4639a406882190c66545c073442f8c761b6c307821910ee199c69282911c4e1fec3198822851f015472840db80aa11b4728402d849a00b4236824d005a18ec01186db0c1e086406d8d45051e199c43a86d3085e38ac3fd849b8c6629fa217c2e31205036e06d86611252228443a888310ee4d04126802d0c76008c36d80d12d4a10ba06dc6611252228443a8883049a00b431d80230db6) (ReplayFast.packedGroup 6 0x10cc37f86f72d9500960168024906f1a94adc483589c226ea411c1c10b7e4c023f1c7932b721a9cb7e85c107f61f8a405c00125f5169e2d388058e4a4bfa3fdc5c107f656e421686a71a851f8e00e8d428f4f136cad8477f8f261a9caed476d8f3210a20efc3fb03bd1d6e1f4959e8eab1e8417446ef8722091c8cd46d1a28244bc13a8f568d8b0f6cacc46c387c21e9cab6466b8ba65aea266c7210999162e197840d06f114be26c8866899b1c8c4c044c587da0fa4470438b90d6176a1c0c38109ea17a43cb838b0b6a269410388fc87170e0427a85e90bc616243cb86c485330a641204381899a0e043b8838b08ee13bc29784c5070216cc2f285d1123207f42c5899e8a5f0e043b884cd09de13142d9800f003a17942e8852f015e02b46a9858b0d8619ac97b93672cdd1b0e0fc820d121d19ae45a81fd117d162e1c085b30bca162c26687710cd514be00e8017018e180c2fe86cd0b661dc42fa932909a214bc3ad86b31aae1b12297c76d11d913462688f2501b23e92268c0e501a63cda262c017001e1314a048942899b0e042f487950b661dc436243c5878a03940788fd8878b3dac0758f228703274c4eb89bd0c0617d41e286af07020e2c00b801d09a2133406389b3123a1a3405d809d211e371c26244d18bbe16d433089b311fa11dc34683e71f1a03c46f844cd8ba2070c30185f5078a1abc1c0838b086e10e42cb89b308ee1a346ac80f11cc10f16277838193ae180c2fe86cd0bea1b0c2da94610bc616242e185cf0702134426686af078a26f44d9875b0d1a1d521e2d461078a3e2c4de891d0da214bc45146d1936656dc4af452f837e1dbc4d989c70b52121426d885d0a5e4a32266c6030bea133496c86b08d87180c2fe86cd071619842fa8017003a1b0ca0885e30b121b4426686870d62031c47e877f1156223c377876d83e62442377c75b09c61bba3adc6c10d8a4d744bb475589b64a7a368c6c3282210d4219847b002e0074b3a86cf818e2992363c0830ced1b0e21a843308f617a41c586030bea16c435785fd003a59d43cd8677010653941e286c311d623b486b88d88d871dfc455883b0406230c4608e11116d0ef62e7854887171b0c1de8435086611fc23c84ef0d8e0e2c4d284ef09ae275c4d989bd07b616a434684851bd2435c10388ab12be23f441d95e325ad0e2e4cf89b9135e27442d484330872435c4ac820d03fa081c463891911ea55a4af795eb010616d41fb89931382262449b92d107160cb440246c78b661dc41de86c5934a10dc21c891503fa165c2e8891c8d8710d421984f508f10ef61de842a8d2b275c1e289af0d2625621e2c68d0d1e253a1dece3d077a108c1e283c709890ef61de83bf098908e611c91d48d13173c2a546798822547a335c4c50855195620793d88c8f1744322c5b50bc918ee2d995ae8c730afc0dd45ed882e580a294c2c30a51164e2bd92d08a5312744a744fd938a1c944c644df8b8e23b2268c017003a031a266c5b12c19131621b84390bba177c2cb449b882e4eb2218c563118d0f4e1899308870317f430387488653156c27389aa85e3156c4df429589c2139c4d342918522269c27289b88523136426f89ae851f135c219843508f211ec00b800f010a19d42b181ec84ef13c471e42658da20322128c51304a109360e5819d000508e68fa853921d108c62f785f90d6506869b9841311b905661f6955c81a30344074c0f101be3cd2068d04b01b23d9a037c72f112d0156315878305e100b6141802c80a71d7493e40458856108c1f78798805b009414391ba804b48bc13f91e0804716ccb0e40018046009476080010c2e39f43af87671da619347614025800200b401280d12a2e185c239847108ca0114000847108e6015401286170ee2014c3af87670f321c047788d551252196c335405581a200040169517004a13d4232847108e6185c1df83c70ee201143678052808b376c7408d411cf25c7432d8e27098a09f402240538ece3bca012c05309de014c068802d2a2e37940008e7f0c2e18e4239847108ca13d46a88ed91d5a202c6c780250522014476e80750c1e0e0443d971f0cce194c36d8ede80a703440008d5b00a6034401695171bca000473f86170c7211cc23884651aa23b647568d8f004a0a440288075070221ec27b86d90cce183c76e87071dcd014e1e883bf095e12b416c402d800211c401688231d0100b600084711b2a10c2011c02d0002185c02a865b00a6000430b80550cb6194c32c802d004601bc7248e271cf24dbc743406f8ece5c5c72c97131dbd014e0298e2504f6392202ac02d2e3a5c6c016405384ee0a34713402d8046000423a8e5d1db208c475786171d0200b471b865b0ebe3bc2016c27329064dbc77886531dd9008e016802301a2356469e884301de349a022c7b12e12229a016c0d1004603d4730884301d235e2011c4d70002185c31a80d104321a1c079802d004635543738053008a3522029cd3d1aaa0f441e387fb0caa34e43858d5d05f609dc34a404581a200046ad868707a20efc16c84330c6a185c079802d00463554373860f008a021c69e863908aa014c69c805504ee5c3c32982df1aca22447148d3280a700b407980231aaa1b9c06880010d0e135c31a84330eea1dcc9f5870b1aba13244948bce808b34f46aa84d70eea0f443b983c71a56)))) (q (q (ReplayFast.packedGroup 6 0x235697583b7282523362d985d107f64b44a9f961527564eb4043800e918f194c9a1867b028d2306b7896ee916f173ca2a4897807e388c22986310f1d19f633e808b0919003e00792ec9103003c79542af801e0aba43fc00f1cf521ee00796b682e7003c0b94835801e4522411c00f2d5520260078d868fc7003c75843cf801e0f3a3b6c00f13c11d4e0078d3a8d37003c34d46c9801e1b220bac00f02e91cee00793608d33003c34c4729801e1ca2386c00f26c91b1e00793ea828f003c0a3460b801e182a010c00f00411ade3cc82e8853300dc14c46959246548a303c4fb0c071694ad5437da9a20df413045fd8e6e0ff429145f58bea17f45f8868d17ed17f6349868f18f917d663f8bf90d22324a26fc62309bd14a6328829726ad137e38186b0899b000470744c599f631743608d14897719343a44439892a2e9221bc10316d610d61db92d0886313fc2904381870228041ca89fc87030e6c1d08b96819f003c067849285e3002c7d842e785ce0bc47ff84951fe50bc624c849d24b90b9e946900f092e499a14ac12b2b41003e1c089cd0422003c4d2423f881a5432059d05705ce483a016c40f263d003e00783eb285602ca00ec5630bb5003e0078294802f452c00b827f050609ac8cb401791b209b4a8d400f803a17f430380b31a96003c3a48016801f02cc6a585fd0c0e003c3a48430801f02cc6a588970bfa181c3a9800f0bea007411f8381139a0bc46af8435041223bc016855b248110d610488d485e3273417888970bfa181c3a9924122e246ac136894085e3157c17844339f0e0364843443182c60dfa00bc4110bfa005ca388163052102ce1c08881139900b61c888e2803b10c4059802d070217f42fa800f003a10cc05795d3048610d427b4433886202cc01685fd0bea003ca6f8243086610d6147842b0e125622219c43108660fb41c089cd0f32532444044339abe0fb4016800f003a4ca42e08301015e12c4b37878e886310c41c089cd082221fa218c02d09ae0e044e6842310fe352c1f78381139a082447c84c511de137c2cf8329903e156cab740b384ee02cc016842b0e120ca213bc3ef27f102ce20785f5001e020c15292dd048500b614a887b070227340168433016609dcb178437097a15ec14a84350bfa007443f84110daa38bc73583bb084509de14a8381139a02ccb7e8277086610e42df83ed104657bc97b92d1051e10c425d4435886a10cc33a808308f912ee2fe86070e9617d439d8381139a133495381ff112e352c48e443189c225f427089b50216157c27081ff0b3620d448895ab0ba613ec4db42958702273410788cc85235994ad3428f87da569a059c4331c7202cc1488381139a10cc21a847b1a9e03f430185f50d6600b4007801d0d8e02bc14a843125aa0a3c212c2c3057a478a194c3810f310a56016843324ba4a348ef928f084a3ffa147c563116d02ce14783290f260a5400782910bea19d411f80fd001e0074059900b1d3247aa194c00f003a0a540598381139a0a44194828f0cea353c07e86030bea1adc25d802d086648c47f291bb2466486430d88088977180c2fa86b7086612ec463827f1fa614a48e544bba51a49848f190030abe09fc15e8da486530a54007801d01663c5a14ac2950651109630c88088653003c00e80af1e2d0a56007801d015e0e043f183ed139a0a4421a8017051e19d46a7808501fa569c72795d30af63da414a855b11810a5630185f50d6e00b421a843324ba49c494691df251e18644048695099e3ffc815907285230e0414a89cc851f00b430185f50e1a1c2c3c986b684ef0e044e686030bea10d400b801d0ee2109413b86b7052212ec7598edd065223d40638d4b051d12ee1c089cd084a09dc47542918c061dc42fa86b711d63b1a13bc381139a109414883bf078e160421b8433097609dc3818428852316043b886030bea1ac4b068290884b10941c083bf078e1dc43b64425884a0e044e6801d04ee082447e83bf2c4510963b8890307021e641df83c70849240e1df83c70e1210a247ac02d07a20f1c17f8ef71b8e398426782e512d123b631e88b491d7003c00e80af00021dc4219869509c203f474a85291b111a564dd89a70d26254a148c6030ee217d435b858105221a54763489187a22242473c0fd1eba3d92470c5a509f60444ad5442d8f2210b4727402d805a0e044e648dda24e44c413a8f5291b345ec13891be91a3125c80a48c7925a24ec3498920918324c44c1822312a9229e1e092dc805b54240168433118210d437e8478805b00b44d988c7042200b4460800f003a234480580ad039207fc45348d1918247ac10889a5005a26cc00b801d01aa026483f88fd2d2a031a463c4d91379230e1f494d491835424380842b04222692453c9a511fa5a5448e44fd862e088c7dd402d89fa123ca8486d90c0617f421a84370866229c01685bf11825b2c25e86f924c649cc8f5929d0c7a184c45a80fd108609a4a8180291f0a0a4c36b91a705be5c3a460c4f12a1122fe1f5942a916b184c01882832a05229e10488fc914302e4184902c89fb13844de44cd899a13f244bc9970e86271a448c00105a9220e00083d1077e0b5243dc435086621ea440c1ff123921fe10481ff11a121ee23d86c78bfa17d421a84330d8e11e2148c4370866135c25d829090f30cbcafc402d886e) (ReplayFast.packedGroup 6 0x2cc37d907e885323fc0ff93af12650b8e10d88df08521be43838ecf05c638c2170c3eb085a1abc189942b11e502ce059909505c246d2475c77126b500b64758883043600b44bb86f902b1247e10d802d12ee59f2489c21b043223ee46e826b05023d6a46fc987005510b621688df134510b62168211139523c61c2832d2d45233e46788f091bf10b446f89cb03fe246a475c40f130d233e10481ff119d23a610d82191f763f141368fce9197249c1908317129110b600d85b311d20fec46595710859232e47d88cb041a23aa47dc5ff0bee086c10c94730cee005c49f48f7a41a482c3ab91f091d723ac3ca89a291d710ac4d148e991d2246c0f988fa91d3234c46fc1c30ee22602469c701134522d6450890d0422244a450c1ff03fa266a25ac4b501591df6b3e82fa86d7087c10c836a8e03081c47d436d8b4a1c842ab877c86d70d64099948a860b1cf42d7955883bf17040ef42e592a6267418f894880570c14172802b081e103420883b70bfe17dc10d8015003e182410f82190e9625744ba830906d605ec1ac870102664e54215829b29161e4c33b436b843622841b588eb21c10dae1b6836b22f522868e3836b21d91c0600a801f035e05ea182c30500551aee10d8219228a463c8e44305881a2652172c02b0822246c015840f081a104410d80150432006c4c7895d132a25d41728305127e5b0c06280b9061240ec820904706ce40b419f81af20510c1610d8219060a091c111912485cb00ac207895d081a26542088015003e05ec465814b12ea005400d80c5114102ce35d80b305ca0b8c822449389e2385a015c02b077e108a06dc8b512b6255c346894c8057087410f802b07de036a161c4730a4d036e24983d48057257406d842307da0fa4015821b043a182410c8701002e10acb2688d30e121bf417d82c3131625c41118305073244c2161c2190436005c23a8687001a006c34982c312f602ac25f42c38432003400d80ab0e460b0a469c2190436005c13485ff0bee19da45ac8b5139e1a444d848b58d261a3c4d6470180560fa41f689d5127e1a3c30494432c9a250c00682190036261405582c38e020b0c16091408e033f0c15f8fdc81b710ac0158423001a006c1f696c301563c5c06d88d31272247c349868f125624d427982091265036e006801b01563c5cb6185ff0bee086c10c80db002d1b464a0872312751b3e368897f231609bc7b74265a29a470415e8fea81af237405acf6304de45ea015c04b26220fb4006801b0156086c10c86cf00560f147ec913d230e03b48f1847723f209c4a21896680574c441f6800d003602ac30285f70436086435894f30e0203b42788f1701fa460401591cb08ea478413880b512cd00ae006801b01562994a79848f0c0a17dc35886d901ae11bc10c80fd0c4200ac10d918123c218fc138950281af18142ff85f70c12006c8e982650436460402d821901fa188436c821d05be0bec37b91e104e2035a380c4f10c0a17fc2fb821b043a182400d8a650e020bec13247018df23f82367c04b26220fa41f686cf001a006c05586050bee03ac07b87010d6253cc36c848f09e2299478b88df0dee40044a282df04363f1c31f821901fa185445a970f1fe211a47fc48df81ee086c0758fc7043a0bec46f90048e0303dc075821b04320f147e08fcb200609ac474870109ee123c23b8473202a3fdc31f80bf063e22d2474c21b01d63f2c10e82fb2036237e171896d0412236a380c701203d1b3e006801b015617dc304873511be1b3c47480eb01ee407480184f513091b3e30285f7002a006c35894f30b6213cc69686ce91d3237c2fb86090e6a003400d80ab1fb248140768985128e478c04d809709e623a246fc5f70c121cd4006801b0156181436c86b113123f649028947012e237c39188f6931318142fb86d90d62182439a80eb063e251c80e4493801a005400d81c10156124a4c3c21d043e0facb6c96d507a926164c38723139d260e4c287231391260620883ef262125fe140826b1ec1067e4bf819f035206ac7a0497f92fe3ddc0ce8f4292ff069c0cd90ba831325fc0c4818f0336427a0c4c97f1e8606247a3497f833e06a40c98f3e92fb069c0c790f492ef0fac0d1c00d043a086400d81a32db10ebe45588af05b61fe4b1a83af084125a61df92d092ab083410188e4922f255448b890c92bf16c4abd46af8c0a17dc96c83f70d5e5b624a9c31b064e255a48bc207119d23ce48b81f311e517360df85cd12a5256627785e092ab07f40f988e492a71214a87494f89de17a24a5c1c10ee20fec98840af801a006c05594dd015d251e4a3872312b5232645d87231191251600a801b0191250e33a94429283262c39289c2927b0edc1bc493b8e4225fa49bc4db2af924c603e822d053524be39794f4925b026c04c8aa0925324a491d8757249924a63ac875f2569249627584e114ad248e87191d1236e28d48e6489385fe224c3f1489180020f4444882d312431be43b6491d8022001c056440982a20e243a1840925e524662d78447269e16342914915882e4eaa488c41711dd243e18393ce920718949a348fd87da16d4a9f88f525a123e6283816f0a9923d6b8588d91ad521862e8886091df17449d5800f27590dae1b58367231923ae876836921b9238e03f807900412126276884928a52366043803b001d)) (q (ReplayFast.packedGroup 6 0x2174acb48e58b624da2471c3672341236624481f4919f174cac048cb87d24fba463c8c7017a02e45ab48c7989e02ec59148bd843a07c245dc2ab07720cd416a930d106b00f40104823888e16dc09695ef1216526c2818501028e0284305866909051f8e1fd85c12d351d4e1c783930712289239dcb3503fe3262394c5b30f1d1096b6784248e1b09b413f918082af00ec0ab813e8e0317440b993ac8df70f64b7f4437838210dc2cb46d187f653ba1e8c309054e38446e483d08d9314d429890f08d5f49e429c910e8d5b0d7c6a781b88d370fdca094699a1e243e429890f4801b003446c460b801a238a304c00d118d181600689108bff003447745f7801a23d22a8c00d11f9003e006800e88530034214442d801a1ab20b9c00d02e50dae006883485cb0034411421f801a1bea10ec00d0fc5086e006869a843300343644175801a05d20fac00d0e75051e006869881b7003439440bf801a1c3205ac00d0ea502be0068dba805b00340a3402b801a182a010c00d0041007ea3a878a80372d6c56b81f519850056187820713bd003610d801f0432005c05f85ff04d217dc33b870300360874006839f07320e8c45d802b1179003600d800d002a007c1348085016900ae96d802a8037006c486821b003e086400b8609085a00b4b2680af016a44c48bd91c508de11d430291b7237a1924286855110424f2ca6b90e1035e149c36840af80360e7c00f402d805a006c1f880ae805b00b400d890d0436007c10c80170c1210b4b26870103b60b92016c2190bee182410f835906b604cc21687328037086c00f8219002e09a4304801b005a10b44d080db07ee0fcc4a488cb06d5036e00d801f04d2003410f80db1212086c00f8219002e006c016842d1342036c4a48269119618241b5c9792c9a088c467914081b7086c00f8219002e2394b6c402d8436007c10c8017017e00ac1f586af0e065b6200dc01b0436007c10c801704d217fc2fb802d12ee19da016c01b085a00b41f8836a805b10b44d0801b056e00b410d801f0432005c30489792c9a233c1cc80db229d239605f801f04d217fc2fb916c8037007c006801b0056252405588e5062e025c47440af815e1c02485c4930b1a32f2479c57b27591aee27a8bf28397072c7e744c3898609d41409038817f02fc01582b7003e00b435d431584e609fc7a740bf817e007c01683151345231627a85e88c0b007c10d8219226a45fc13691b885cb1b4406d9140831b06340d290e081b7007c10d918b04da471205fc6bb003f007c10880da803f24fc00f80bf1345036e49f801f017e036c172890d13350b9649f801f017e181427a86af05c9036e216890b127e007c46280db0d6313d4a304605803e518448540db927e007c485842d017e1abc2e885b50f3617dc30286b10bce482427780da918b02fc2fb8609118a23cc3ce87351306484a462c0bf1189242e49f801f017e246c0fe89a2919f1c8c4bc45718b6a2fca05fc02b0d5e00ac1f596d904360864a75401f927e1c0448b802b07d6086410e82d51216591425b84b1091e12e415b86050bfe17dc10d8015003e18249d38423081a10440168571119e51cc3a5817b17e6248c05f9306922f086c10c895528e622f2489d6df2d7e0d7a486c31b0059242e10e8219291e00aa484c12b2bf1241e1fa873891ff167cab7956c91f30e541ed88a527820eb4ab240af87e604ac05795d291e70fcc1b548df872a1b1246ec41711d502d610d821911ba244c05a48db908a5b9a469c2a3006e0a72405c061006e18cc40548cd8c9e232603693588b27164c9d648b98f060d0a359c6010d6522d6277953a91670feca4f45438052150a450c0292a61224600580070301009601280fc884b10947e944938b6e124a357c42d0d5d169e08985a684a300bc12843cf8b0a0f3a444c6f7264910be01a842e9103174c47c4809929623323bec40d271110c62d7843080df0fd403742e187860b8233ec4ab0cf90a6631482988ef7536474742b98ede0ae237dd4df10111afe1f795d08c2f09145d4442987e6220220ec3dd2d250c7618e96a087a30f946ec43cf8b2236f2171c6172a310b861e883ce8347140c29140a9855602a2059c33502ba512a016c42d01662574170802d07d60fdc469402d834600b44ba41a383465b6434382e312e225940fe820d0422241c45c896d2ad216d4af5896325a22584085872308390b8e0d185f70c120b8c46285b50d7e1cd437d89a112f222cc39184288df717dc3048735041a22cc4648429882e10a235fc8c52db21a1c025800d003e087c45984170ba22eac44885e485c7087410c81a32db21a1c02586a90db217fc2fb821b001a005400f936708a60b8c45a84172c064c4417d9359112238847228ea911123af4310970f1de50b8eb6c86870d52068c9b382e30bee18242da95eb25a21cd4368810b13aa10a4209841712162424486841d883a1dec45487ff11e110a6b6c86870096003400f931111223c32171c1e1114258442da95eb08264b44368810b05c607f44d042e383fa26644bc89910b52568a170c0b312ba1abc21482e105c6236c0f9942b120d0b8e357891e85c30b8c17044298d5e086c10e83b707d61df417042e3ad02245a170c70112c902ce4ae830f13460facb6c82e105be086c07b830d01be0b8c20886bf085202cc38194428167) (q (ReplayFast.packedGroup 6 0x25c42e08411294a25d499c84c5019a27240088087014252bc27b81af137927264b885c112ee58544d992f71396262c4e48411019a13141f7859306d60084a51806900ce01740c39587147e44fc8c48f6d23b2009c13793de939722fc4bb49bda0f203647c049b794b6344a4d9c9770aa225fa4c5c9712cba25da4bac9751396343a4bbc98b12ee26f23fdc7910ff525de4bb89ad136d25de4b889b71366242c4bb83fb12ca579c4b686d1098a0334a4b90510a3e03647b649b3936626f64de8cd0936725c44db957107f24b64994890b12ca027c4d98cd1041a131406689d7241e579c2e881c30b661dc43c18a631132047424693bb0b2e56cc28449d78e9a23da4ead5e50bd1274e27789d1888e11ea485c417101123666a988b30df21f8a249cecb0926242cb7588d8939f028c01049cb89c633da165c09b0d220b2a0e9c6c103a5271638b81070a1126d6355869d005526162e380bd12f71b0449b49719a2e25ec4b88985136a4ebc4bd8985183e0c7c68a49b59396307a4bbc977139d26164c283eb27f225c44bd8985275e31741898d14930b33444de898512e223f44c5c9c519a125c6689897b136a262c4b889b913052736207879926a125c64b88c1b061231624b8c97104122a6c1848aa492e30fb4a1581ff12e127264e48c5b063e2f9a4e4c313061230724c5cd131306344c4c589ab83fe2da24c5c98b135626d64e48cd1136a07f45b249c993922734108820715c5273e5f3830f1805273655f8209199927264bd89c913970c6c66849c99316261460f89bf882e0aac1fb89af0b26249c10e836b2a024baa2c9c15b023a164a4c2c97b130a33424d9c9b318760c9c62d49b3861e0c4c66749a3a6065a8a4bdc97b1a2d26662f994909323017c0c2497b92f626644c84987923a500a4bdc97b135a261c4d149ad8ba223924c3c8bf130d26660f98b6893232b944c389b912f6261c4cc8ae512f6262c4c38d5f2bd61cdcaf58d5f1366032c4c890990f2e0334262909093331544572498799a2081c668898b12f6261c4cc89c50ba2105c97593ad01820dac0ec8ae49333272c4cc8ae52bd627249b389bf1359272e4d188fd15c927260fe8b531692435c58649c787ce16b43468efd1bd1261e668820719a225ec4c58ae5130e27160fe8b68935b07f44d64987abd6261c2e89569138627142d28d02938b26cc36288df071e31a24e1c1db2bee27061db8f2e937f16942d48ce4937b081c572497b9a2608244bd8ae4937704c40da497b936e106c4bd89b987da4fe24dbcd13136b084466849b3991a1c9c68149af87ee50ba4d6c8df1659268e67d8c1f21ae33b24bdccd11a26082457281ff1316357c4d7897b163e2c345ae934d07ca0a9c3909563134622ac45685bf26aa537c16d883d294a02545968737058a042c08e8603044624fc2b68afb2b8201dc0798f6e92f707fc4d7898b1abe10444d9935529be3cbc2e1897b135926ce60f8ced0ea231724d8c93f26a926be5b4898b1357357c4d58cfb09c2171c4d6cc8d1ef223fc68149ab933e574c09588f3813e23ca4d3c5bf26aa0764a5280a1023a0dac49347f78822549a2bbc5770fed269633283990ed526464c88b1f017a2d4a4d1cb1f16921d4458649a1825606d24cfc12901465c324c5c98b14c5267627a873c93371dcc9c64999880a2da247ec5b511f9262e106898a932f0fdc4b24237817a1b0411b498b94c6262c1018ae491271a34a6d43a7854e0c2416542378d1a13a418991950de20ea41d392ee814f105c0e186a907e20aac11b94f71c8e220c05382192252224a4c5c98b132526562388520932707e45b44991817202ec625498f88f2196470d498b931625fa4c6c3f312c9262e2a88cd08ad31b0405e8568930f100c62e423585560fdc20b81c3046e391c11a821905fe224c06180c1130e44a24c4c21d2929261e2c08428930b0c3c62e498384122b924bfc97f1a2526062e38a5292ff083c531497589c225d24bdc4e119f525e62e38cfa92ef0c6cb59497589d633e24b8cb0d06122c7a46fc72311bd0986aec826100d6528a3d6c66506960e643d6477d847e5bb43be496d8ba21fc24b3c417122a4eb40ad821c92cb16d4a9f92d10076258e20a8701010e4eaa4b0d5e7001a4ca24aed5530e59256e10d88ba8eff17043bf49598b6213cc6964957abce04749949615124e02841b541598f2e0562164c095059125561ed83112329254e2259608929b0fbcad3471d8a0a1c72205c6c10816575a49ac4110ba624d433c492b83b2028449f836b1255252e03e8ac100ee00824a4c5d302ea07c24a3d30311e1251649d8676928712bc48d494182d24ca449fc0a1014a008249dc6250c4622ca467c1db076e580a092c1252bcd208e27888228b77021c0d9811b00660082092c5d309fe049409b85bb1b6e05d40108461119d16ee2e984ff0b7607040f592eb11aa05d41e38fbe9273174c33c84112652579c49ac00d275914be2e3852e9267141c0b7812329410e2e41c838a91e70dac479492b823607a2493c417043a07a2491c0bf28d9247e3cf82e892370fec2e0889703be010c3dc84530c5a22ca0b9c1730a3d23ce20888f32949245e8b485da922316c427985e2921b16cc3ca85e49213173c9cb48fd87ee4b5c04f92d10146181247ac30f279d179e2e885b50bcd23be2d8895891d3) (ReplayFast.packedGroup 6 0x2c2e1588020819f10541fb81c30556033a250cb1109422c2a54bcc171a11291615887aa91770f641eb8bfa8d470f241dd835c819f033c4cd86a3043608649c940cf855610541fb81c1261a0b54441809f019e0f5417c80c3117528ae54d85da944b1d0c5d84a1fac2a4cecaf34a1d8e862ce20a6c14f029a2ce24bcc5c512f119e633c801d944a083c00e8a1d14a6287c10490d713d658545364a1f841e296250ec33d142d282e51e90d7148924de34884f7254520f62e38cc29027083c4fd41538baa054a3f7cb110d262dc2150c25305411eae20993ee872f026c54b425f84be0bf21c0c381072e28aa272d69110d5081634884e5040a1fbcadd401d803a19e61078a50803b007418cc20f144100769ff801d041e289449c8a6d067a3332102c59d107a204c18c401d94164ffc669820503f62a1433c80b715ae2bb42e386c1126e1eac4368ad709b2171c2ce801c94174ffcae18ce1067a083c50f8a0b21ae2872670d3ff19c259745124ce1867a083c50b875114d933363a88a1695d71a445754c7f8d263472538c09b14e1224e449848c96271a343488b1297ef0c241898c2691271a0c1ea44db89b63382165c31f0595130e2d48892802b083400a4119805e04621d2c4c30749250663f8ccc91c31bac5fb48cb82be250245ac40d11951c0620a870090170a4c4054447888e22d22acc55911c12e8e2028ba28d4f017446b42518c3a09421e7c58f079d0ae61ca82b8875f0f641d7421f8382087a1fcc3f90d4e1e3a674c403080a2c92673c5c716353386360869119c1243e1ec890e940b25cc99f8a0499cb05d40f54ce186161bc2667cc270d1a30a2666cccd187e0c7c5f24ccd86260c246034cb7adc25b8c6204ca789165b92649cc4118121d4465d4c7f864e0c3c18d8bea98fb090c020803d03bd033e15580ce98e7358c9574c698072114a61dc5fd18760212633c081188f112c23e495b87fa584a1a2cc470a9d03d662c867681bb59fc06e80f501c63cf21a0c3410689033e12d895b019e0f52025c04b12021a1c6b8495b866e09744ad4c5d8e4a2d8257cc0bd15f1316e0ca910698b3117c326854e98ab15eca0f4c4f8afa15ec2a540d5a0b603547f24c4b8be64c72623c5050e950ab61568092987700e401a85228bfb017c03195808a4b17f42924c2f8b42166c5704c1d8a9e141498b4be7983a02e45f34c1d96b602f4592471ba37a47b413d918286730f5438d83390a99306e01c96f2981f03f4607828704da4692607d22f04e2464a601c2ab07d6562c99a4bf98bde532a2c8c5910e3529865308bf7252a1b8c94f4bf78dbe1ba494b49f1944202e405e89f0831742bc8de818b21d11f263e496c5028518be16c862f05a51c6e2c7871b07a92f9e05d8c508cfb0ab433e422f8ce208ba591c55f199524be5918bbe8b7316e44974bdd88f200e42404bcb9fa24ed25e3c12719792eae27f854900da4e5a5d4c327061e0c845c84ba388022ce25b5c327061e318a5b2c30f16492b162cf85a115892d76190830f17292d4e3918c8a91bb0aac46e40dda3d6415c06e8f72944701949b5469d8d3a493c4594753811e12320bcc1790ea62d4a0bcc753144505c60bc81710041288e1d0839514452d4e518839b18cd07be0f78c770e4231ca5a4c39317452cd62be94f8965b17bc326845308fd2c8e190830d18812c3666180bd18812bee390851695e313ac57840a3813e028a578c4e719e12a6e2708a9a917b105c45e40a3814605d2571c09f0adf05a42b749cf813e273a2b1c55f0ac6297a55fc1690a96018c0d949df8b36277a552c59f0b3a33ca54dc4e719c529fe24686010bf21d2a524c4e7149129de6a988b30d4e1e82529c5d3082e4bac9d6816f043928d627084e7196d277e2ce8cea915b05a4ac34553a836470a19ec2090aa60cf441dc1ff150912862af84a08aa7154c9d389de8adf057c010456d813e0b4a250c4e50b3a1c8434693cd115222ac456884f107620f42ed856f0ada1284ae28db293fb057c08e81b48aa7277c19e820f03fe27f42a989fa944b083c453c1ff13f5154ea678e0107ee4bdc180812b280e574c2be857b013e00840b481b100c6154c453957693fb07fc107833d13f607fc4ef92d9067a27f43bf8b511abe07fc5b181ff16e607fc59281ff0d562d6a4fec1ff067a2dd40ff92d9067a2d444ef833d1abe07fc5998b630abe27f45ad4a198042182caf64a058b8e1364ae049fd8b8e136447f49e188c2152a4efc33d139707fc396c211168d1aae27385c7130a2104ae0433d93961fdc19e469b8d82296233ec09f012615fc34d433d84220cf49b145bb80d2008219ed60502ca272c10885bb02ee580c1e188cf0ba6175433e86ab0f3a0cf233ec7a10cfa0cf639b8c79193a07bc19e45bb926604ac2dd95d28d574b641fb81c30d4e170499488b311320b5404f8633091a559a33ec1c30b824ca4adc8d530cfa1aacab3429587ee0a521c5c38b0e59272e4e589d78422082456349cb9a9607524e4c97112ee1e54689898312eb25dc4ba842a89770cdc25d49bd9c9e02241ea8101820254cc45986b38be61aca4bac97112ee1e544ba89ab1a2526ce01a8d7693173ffc8ef80d520e525d64b885c112ee0fbc2a88411294a4ce4b0a898b1366076c2c9897512ae26fc493963109ee246c0d7960892eb26cc4c589770aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2cad446cb89c2292217fc2b305fd097e365825e8dd30a4c1ad46e38cda19cc01546df8b82458c45946aba3de1aac36f86e325551aae95986e92559095612a866d05450d161a2854a89430fa4aae431989fe58a210ec20915d9080620b8933059a0874a4a894883f700742b181fb273e07ec4f78e0113f614b452d954902fe1d3451c8151278507ee0fd8812803b00742b189aa803b08040fb8563063200740ff85632b860cf40fb8b750ea22c5200ec1ff0416123c00e8d5f06020cf41f486ab0ea21282355cb7116c21aac5ac431983fe158c18c8b5129be082a502cb5b0d822dca433c00d036d0c662b1881284170824542420183fe08442b18b4683ef30b418c856303ee080469194df1abe07fc58c8b1d09ce157c1d58b1f19ce0cf44338b02840307dc18c8563162e08041058a731a6e537c58e8b19140a2c6a58bc1ff162d07de18c856303ee3192691c1ff041229ca0fbcb2503ee0c045544d1f823e06e21bec37d0b15158e1088563185a54bc620430b87d653520e9c30b03a5345e2fd964e9a271754672c411008925feaa2829a8ac733942b1897e9a1f17bc9b64ced8f265322672c7f719c92fc604c809717e133962b1821118f125fe1048ab082e705cca1e94a29273005c9618f5e924b019cb0045638ac60844104952f158e0c041f994df03b6336c65d8ccb09ce1d441d58c09067a25c22b1c209042225fc9b18411041e27ac70089390b825294b20856314be298c08587931302296449280cd0b3613ecae08a6b0d8221ac4368313109a223c91e93e70a2d29463608cc292ff4d8c10783e90baa27ac5368e010ac629444bf8935926a19e2528ce0114be167c6728a5109ce0eaa672ce0114be1c8496c85bf142e3714b7b810b2ba9334e20896b92c0124d62df94a5126a504a666c743196931f61c78a4e95b3156c2af8ad8983f307c3a18c00973f33b43a18ca489b313642ed49818b8a260257dcd010d82347252bd65f022d293e3a1836c9477138456b4a3380661132403c3f50e5e590c43247cf9cde50d21a4c349021606e215dc32d07ba205c15d87fd068d102620488070ed1072e0e590a885771dbc40a88170f9e4b8c15d4a0b82ba59ca176c5a505d928261dc94a682130ee408449dd8016001c0c249b7936e2774143826d235927768b9827b225926de921914d04e24662244c489161d25b65878489165d2556acd925286f30df41bc493d8ca600aa260c187098123a6003813c90af13ec42b9536915f17bc98c8e6a911b01ac0db46c78cfe1b1a445c3b91279217e19a81212b21099e13382a490a3174c67248398c9a35ca2a9c553238d207e40f81a703223d2240fcf7b031e43da3fcd3f718c113062ae89b68913088c57e4451897e1304228848900410ea61ca83a88feb0fec2e095bf18f90796a9b93a903c90d2e981834a8f971ff440b890e8d3f1054a3145a78d3e1ce2116c22d028907360e688510b4d1bee19796248d371f2c0f243e38b4637521ecc3951a69047e08f812f00410f462e092f72b6656e4a948d5287530e7c5cf40b794d202dc52883d90d360ea42a88cf90f2e571c2698a1707c6296453683d107d25574510469b94a20ea41ec85510df627ac34d8a6a8df7134c53643d9a84e0ea41ec85b50d750f66a138a512a8202541d483d92b8e38043ca8a6b145e29b452c868d2cf216a43fa44c3863e0f946f843d98752173c5358a5f14b2121432285a32a8202543ca8a6d0d1a1c841ec84c28acf17444ce43a9a75e294453583a909b625c42b38a6d13d61a6e4e38a588acf33347008a6d145e16a440f88a31006102429dc28f14710ea626d853b075229b229dd55b0216136c4b88a6b14da297c2d4868d0e4252ac97f44db8f2a10aa269c5cf1219127e27d8afa85db13ec47440b7948e02dc5348a512802127c26994171c0216a41ed8a2f072a207c45787f911ea0bb46698a1689a7500424f94170b52297c269872112ee05dc51c8401071e1b1418d830f05da285a269c5b50b52297c39089731152213c97f810b27164b446e2809507ee28bc50b83950d260c6c1d7449f92da505a0a4c1490a750ea62d4876f14c627ac52f8a5909f617240de885f2ac1039e20188de816f29445238a69016e29ac68780e705db500447e8a2081cf343c16f80cd09d21a6c4aa840306220b7c52c940114da02f496b83f7012a027c4b28a39071e136c4bb80a3292e032402e8069093e34d41d483d705da28bc3f98e011116246c07392cc893f02f42428815102e206c9a58839111e134c96685670cc2127c21d847e89b714b43a1874d24190f66aa98778816f29a468783d9016e293c50a90d714ad02de1ec80b7141e282c51d40b794a20f6450b83db1bd222ac44782db0f7a1a3419387511442245427480b70dea198404d958f075e03e4110828700e20a9450443d994d629445368a4707b2242ca0043d9942e0c9c34880cd07b2288405889dd0d363f6a1ecca21080620249948415012a0f6451095bb0fd2205c44686fb09b628ca505c7771415343e4fd8cfb83fa291a67cc7972ce10f8e50b8a6d145e27ac1f18a5e99ef0eec1588e4e92db25b45364ce18a96153c28293172a6933761938a0098171a6c5104a3d9816120a519ca33071e28f2669d0d714b1277604d809913b933362a889fa982f138466e4bfd8f265a2a5d8c09717f9) (ReplayFast.packedGroup 6 0x109407e40e789ca08140738d5f04150d1e4948f8a860f28f433b8482840b07fc18381ff040a039c5b1420581ce0074102859b0f7a157c393956d11521ffc0ff84e501ce0a3c1ee8b39068e020c1a4455f83fe2dd21a3cb01068e2ce2102c4e52b86039c10281ff16e508160ff84eb003a039c272859b0f7a0f74af3810b0abe1c9428b87ad12ea4ca404a83ef1602020c9fc81b7164a232c1028b508f7b07fc599459b83fe039c10545178b36171428b47af940a2c921cbc39715651e7eaa392c303711cb643381b886930e2419683488c0f03fc0c243b18732088c18b83b088131c941c484088bb702ec660434787ba088c1a345d7928e171e20096fa870f1a3c6794347870e0d1a297c3b72cd913960ff80e70e59136694a925f093a40020aec15d10bd10ce349895d2b6d0c1e0738b1485cb171c26c42c5828a07144fc4047889e149caa8804683b3030430540e783b2039c1728d5f05890b960ec897701ce233c4eb42c59a96260a0ecc1d901ce0b14ad9801d154a10cc5fd830705c910ce16280e72b6607646af82111976336c1c5d0d71985076607382c510460762183c4e718210b1610489d70822076400e8d3105890b962e2832918510b162e28ab115de167c10eca3b065107660ec821d01ce357c17282c504223362172c21118110b1627580e71abe1754ad9879f0d6a24dc1088cba843b08240ec8af10b8a2a845768ad715a2156c2ce892d0d220e2a0ecc0e70866076cafb812d07720edc89b892a81f3249c09081b481cf03e40ec80e7043a343460c8ceb0ea2315a10ec21d01f2076407386d12bce042cb03960512ea171499480950ac6277c6758c5719563de416284e7065a101c3a183890bb6528c3d78868858b306462b8cab060e332a073c2c503b2158c07c8d0d183233d462b859f0612171c270832901ce201a162c0f90baa084466596fd19c909de2738c1683b303e410e8109003a04046868c1919ea435c67541018212105c0e187712bce170417283fb023a393c15883d52a3a2364080410983b204240ad898906d5042620b8927275a04742c98585021103e610e8277042203e46a596050bda32ec6048c410da21d4466d40f9842209dc10e89750b8a155427285630a5e03e2110c5c519e632d427382dd1136570207cc59b15361f2c2ed88ff10d221ac4368c2919e634049a587e90f7a0f741538309013602f44c282c501f23474110822300e258dc5f1452f843a09dc10889752bce042c27285630aaa17142cd8a9b0a2f175c2ed44e589f615542e2859b003a2a6c2ed886b109a139428b88ff1372336a28bc01d17f63214640852f192d139620b81c30ee2579c2e0961526520b941fd810b023a393c28b82b10e3e0f546a988b31242040213bc59b043a00742df82110c0e14b46a5960302ee09dc591883d1812330c1db8c9d0e4a0f7427092d1065a0e242ed810b09c9181e108821d0b7e166c00e897512f23de427d88f10ac6243c30394a50216180c680880509c2245a487c01d11e2158c2cd95e70216243c43585db09d6138467f96fd1985243e426880491e3269c4ab8c790c0f336c3038cc28f9731443038c648baf45a44024307854e0c1c1eb83850f96243c47888170e3e1fa495088b285bb1c9416e45a187de535213bcc791a96323210eca2b041208744eb8d4b15c9087613b85d7159200742e2855513ae2b4410e894d0b4108762aa85c5003a16842b180b10a5a1d342aa8769125a08743c9902684ef17b456c8979003a168413b89d6900f332c6a58d028ed31d0c55c45d784122b844eb8d4b15b2175c219460789c223fa2ebcd4b2dfa25c42e2801d0b432ac45778a3b11fd10ce68989d6843b171458f821d09d61c941c487432b490b761c48768859b155430342018aaa23fa00ec01d0b42166c2ce82dd059a08042198e01041e07fc4f94433803a16842cd859d05ba0b3410093a0859b083c4f18e011495080616e82011c020752100c2dd003a175c2cc8c2f07e64b449ff8429067607ec09182cd124e334c10093c712ea030c21942dd803a16842cc833b25ee07fc16e856315090b7600e859925ee16742d08ad1100e1f1c00e859925ee08442ea82dc900f00742cc92f7185d0b764038ac4803b007416e93fe85c30b843424a49825e272e03f81b885bb2c6419d89cb0ac6537cae992f70af6105c975902b05b911369d68a490899272e00e89ca9633275c00ec01d06761f1c0fd44338e9a083ca198432803b0fa419d8b71003928ae1048ae08f1f0e44a49401d96b2537c7008b610eee07fc19d8b19003a14b42e2934d162a1e3c5154b198eee175458c4b6187d20cec5b08b71a7f2158a5b0cb6103fe0c045ba4b61aa5e2d660ff820a90a7214ca9b4b19963210aa09ac3f3026a0004a694b1f84122ae23c7c86b25c62dd4adb8b50826b0fcc1978ac10f1e3b1409a8020963b333c6084b1b810606da538ca712d822c2258cc7c70f39196e422865b28e129161978ec5023e1e3e0e38a448f17574ca6f96dd2c62061216ec0c10186347a128c35505b90466128934902311c1e3c587070f1d2c5e04c8bb0939b17544e64b0b8a062f1a539c84526ae196e32d854e8d734b2c36644298b7e1ae42144a5ba6ee3d52226c1e9275a11349034a49a40e00fc62a49ef8d4e589a4d5c4172b7a07a24a4c31b17010d8601b83609267)) (q (ReplayFast.packedGroup 6 0x8de107821d01ce30fc11b894117ca0b1c5c482c9187204b496742c9883a22ac16d868f0e461ddc19d850b03a61cdc08591c527160cfc1644237a6ce0b3461c420f843a083c11b955b0216357c07381d316c508de107821d01ce2d0c11b8b070ad22cf211bc5b507ee4d9c96882a9167d083e10e820f1abe039c17580e7046e556c0859541012a357c0e98c19054e1c8c22442379abe08dc175cd0b0552556a11bd2d92ab6042c0e98d5f046e33aa107c0b9043a039c1758941041d0bae9b382cd19950b9602e91f6859b16d41fb92d10553042c0e9421d803a039c3bb86b683a713ec2ab860281cf074c10e80e684ef007463041d381ce074c127c1fd16e9074e12781d301ce08443c895712b664ca4adc80950d0e07f45a88b5b162a2d8c24284dd07c657d2127c0e7046b0074110c1fd16dd074e0e98b7503fa039a0e9c0e703a608760fe8b2483a7039c0fe95e7021656cc187840307ae2d8c5b983d90e4a205440d85d70fe64d2c4478b5b0b921b0405e84e303a625ec37882eb07a61bcc15484d50cc6183c34b805b0fca093a108c791106d054ea99841881cf00740a985bf04220fb46af935525b25294085811d127e039c6148d1b16ea319468680b9043a1e5ca6a81e51969087668e8b7518ca02e468685570e4a07943d68cb517c6059cac340e781ce1e544ea40e7803a357c683828f01cd084666d801d02a60fec66b953f25b202843fd8cb7168e310405c820f99b2032c0668a5120a108266578201817207920fdc01d19f9075600e82e882a700740a985c9019607ec1f68d5f0402075468d8b7519e634345f38797037e12142d184fb1ba25354407869b196907566af80cb0b922dd46328cf31a3a34345f380cd037e2bec0ea4201ab86032c26d801d019a13dc68c908b18c107ee66d80cb265256cc04a81fb03fe1e44adc8687168e332c65d8be709f6168c26e8dd10b9907fe00e8cd683f7032c2e48b471882332c65d8cd917ce03340df8a5103ab13ec2d1848512f6372c431415382a607546618d0107da14b499487930da25b74b1894d5030a2f9c5ad8ca902a240da0eac1d50efe34020eaccc1003a55c466b415382a6330c0ea8d5f19e907566808d5f0676579c08586bf003a34646778c61184a168c1ee82a705961fac427880482a7054c9b38cf482a7330c1478b5b081232a2073c01d196210245b7401d8422082400e40bf80fe06da00ec0e703aa039c05f81fb02a6083c0ff92d9003a28bc3bb88a70abe25c44c0820083ff087413b81ff044208d451741ff83fe4e9c00e42778cf226043bb89710b3e13941944221803a28345138a29013610ca10ec777139907fe0ff89ec83f7054c05f80e7041e229c2af89810eee25c40fd82018b3e087452c41fb83fe07ea0a9d36301cf02fc100815304421f1c073421d89c20ca2073c77701ce0cf44b885c50b3e087455842218402039c05f815310760fac3bb833d12e2158cad3874d0ed2226c2ec943082a7080405f877701ce0cf44b89367135e4b6411081530ac60b9408582cd04ee167c3bb80e7067a171a11bc23719e90b96479970c8443039c96c80bf03fe08842738b50844307fc07392d916a207fc073936716c6039c3bb833d075625c2100c0bf158e039c10089bf03fe2d1a100c0e725b24d9c3bb833d12e207fc5a38ccb1976158c273820083db12443bc4153937e039a05fc20f03fe02fc0a989d715de27ac542879310d9054e0ff820f02a6336c5368b7501ce23646af89bf0abe34342b1822112e9054e0a9877f01ce2ff44fd4153abce042c52380e726ce0c0446c833d19962c8c63c8a350a2e25d205fc1ff041e175405f8cdb15de34745368b7502a613ac46c8d5f0abe31940668aa519e6343427b8d0112f225d457d898509f63b342428ec910c502fe0ff820f017e275c4f58a85117e039a05fc1ff05ca02fc4ba86790abe236440940bfabce042c1fd9615265207fc107852d0aee07b446c92d9014228e453589fb003a285c2758a2f07ba1d34a19855b065a145c52f8b67017e012420389270186147c46084af096222cc7c5871f0d161eb47c3854324d1101e52c8a6b1442033436084071e0615ca0f6c57705ca083c2ea855503da13dc296874d2866156c9494555abce042c0738d5f060222fc2968f7903fe15522bbc28f05c915565b185770a2e2cca172c1ff041e33645238b4701ce4d9c4df88d9067a332c6618c41197625d42aa82e51082261207cc9bb01f123c6193831b184d1eae0e0812b29a600043d5415382a6039a2afcd4b0abd23765f086c117a1088614782208403171410048d9a5b2039a465c3270636285212bca0b139e059c12b46798cf20cf407345c78b8e25c244dc59f0b8d21b6b3880e690d7094c69f837b2bd205ac99348698ed22b92433c313063e0c945bb485f8a6241aa0bec05f02f915de27584e716990e5e58b83968ae702f415383090aee15ca41ec56f2bbe0082403c74319391fa61b581ea8f971dbc39394fc8f7b50cc53141fb83f6158c4f646cb871e31b22e3c5c5065116de134893888a316dc228449f8b4a127a2cec72311f10b962ce82e48b370f5c2e34135825604d2214ce010851157e1f6893487b30f5c1ec44e58d9602da212c1c311b907de0fb8c2a83f70cec0fd43498cb22cb200fc773003d082e55486c115ad039e0ff80e6840b) (q (ReplayFast.packedGroup 6 0x15ac15d40a983ba1c8c0138201042602a408481ff03ba1ddc174831b05960e5408480a905d2007418d83e103fa12244118b5f0d8655b41d6932285d300740fe8b0e84270774391801d03fe0774109822f072a33bc166c31b0d26026c1d795b68597104c129879d242657a443587150ce21cd2117c01d1849084e00e8027082608040ff81dd03820fdc15589bf133659841098395045e16a4677422f8d8a0c84ae44213ad06094c11782188403077400e8777123d077e120803d0252077a0eec01d004e08844df81011a3506fe271809b0d22168c3d385cd107e0ecc0ee82ca804f009c0df95eb185a06fc01382131abe1544af5828f1666322c1008c6c842706fcaf5802705d255a41758213067a04b4166433d991631f463642eb8426009c0df82e9061e57ac64b852d037e55a4013874d2bd656cc6458c6d0aae58e2109c1bf004e084a174c1bf004e084c0df80272bd60aa60fe8b32842757ac63c41ed9656155c0f689728413155c0f6d3d7093d079600e8b6d03fa0aa20dfc01d004e08240fb83012ba64bdc7008c5f0af6314c0df8b210daa30c463e933d187906fe00e830118be380462987210aae1dbc97b859929be3114ae98095037e172c0fe8c3d051e30c40f288572a6e038442a857525c607b2104c0270412084c20892dd06dd084e29680270412084c3a6821d05d21ddc3ce81ff061e4852174c01d004e0dbc1808d1a8427007436a857b25ee3242104c01d004e0e0c1098d5f1a0e007401383830426357c17495d329be04ac104852d0e9a0874175878b206606c413780832d4e519419e42eb803a04ac296874d043a4b741e082952d4e0bac59b833d8dde2bf2175c01d0172079465842e9803a0ba4643421384120bac15382128413007419e82e9060208245b64383851e088600e822103fd0dbe00e8c9085d70074175433d803a0cf46af8c870602341219ec2a901ce00740fe830116d90bae17583f3065207f40ed8b5e8653007466242eb803a039c63a42e9803a31ac1008b2e8553007466a830118e90a9e00e81fd166e398c5274213803a2d041008c9881cf0074b2c40278552009c10980e7059a04b462b402785520ba40738027042655a4166810b025a0a9a174c0e70426154415482cd025a332a154c0e70426009c15482cc85cb0edc72542cd8b6a17449c589c125a10a9e18783e10e46175c6554213803a084c630426f803a328c3a88bfe8427009c3bb80e70a5a084c20d879d061e09bc3a6821d242909beb03826f03b657dc1dc93b9124a32b2137c01d061e106c3bb879d067656b2109c0e702e71fdc0ff4027804e319407381730aa255a4013833b2bce56cc109810b18820f5c62b8c6318661c9419385d682e70074630802781ce009c2e888e501ce009c0b9826f059a100c1eb95690a5a1d342e88c29196a33cc3a182a7065a34042e4848513860cec39b8d0d09f61c942d18f071e122042166d56926ce0cec39b852d0e9a32d468687430aae1c9495e426f81ce174447280e72bce047419d8213265256cc1fd87710b6a174429681c104de1b4472794970116165c36f86b30a1109beaf3811d2c2a4ca4ad98771061e16d4ab485d1067614b40e080b50d3a027c0b080cd091a1fa42cb80690a121c4c201852d0e9a09bc19683850b36205411c88030e860dbc29991dc84df32cc65486c111ed05ce01380e70aa20cec0b98cdb042716d42e881c12b664ca4b0a87912ae2179c6a995b52b7105ce07380272ad21544403852d0e9a174419d81c911ca05ca0e4c79b2df21cdc0f792c882e7039cab4852d0e9a154440395e702e62504368949720aa06bc06c8f7082e70074af3811d265256cc1fd85b5112e58543b881c9030e0784ab4852d0e9a154440382130fa24df42e8833b03820adc05a869d013e12343f4859700ce017428487130e5225440b9820f862633620b9d18d23a23dc48a1826f0375009e00e80271a36007407395b3083601241eb833b0a5a05cc107821d2cc623d440c87a9003a55fc683420fa65256cc1fd833b082a058cb0394af00ce1b44aaf960b28b60dfa0b9c01d2bce042cad985c10836012418783d7067614b41fc871f2c16175ca2d8cb1003a106c02485c107f21c7cb0a9329013e0dacaf3811d139e042c1eb833b082a249412b838307520cac4d188f4809300743aa402781ce009c00e8d1b07f633b40ff4027803a039c0f0833b0a5a07240c382e92bf625ac35b87a107f6579c99496150b2659a4066820f0fea0a3c3a6821d042645dc3e987b5046e26c4050804902c205cca518f8f00ce009c8d9826f00e908de99483fb0b8207044de420f803a0ba435b80cd2cd2585499495e70f424b6404f84f702e60a3c3a6821d1f1e03cc95240e7846e083c67480e7059a4d9cb5688df114a2c542d4868f16a2208c5b942cd99d22d941ca86c316c508de0fe820f859a08dc9d7820e859b2d1c10780e7059a0b944118c9282bb57dc0ed812d02ba24fc0b381b300c22822172c2cd196e31040738777067607bc39b80b92b250b369b38ccb01ce08dc2d284fb0b6a0fdc968810b25b2172c0df8cbb0aae1f2c2428cc2846f07fc00e8d5f067608dc07342c9803a02ec05c8c4c846f1ddc296959b0e6e0a3c3a6821d2422037c07580f1212e408c1728f90843b0074b1f420f841e087411b80e72ab6042c6af81d318ad) (ReplayFast.packedGroup 6 0x2fd461186c318290ae600e8e708553007439b8954854f19a423784750a9e36ac8b287450e7103d604180f48543007460296a918e9097600e8e5e84b700744b64257803a46f48df91b721524f942878800849f0074b4f4235803a5862100c01d075231d41cc8bb8839302d41fb93f90391075e0eb8bd50e462e720ebc7210e4a2e820e4c1d7039202d44cf801f12ea0a3c6258241133e0fdc4fe952714320f0c2b641e7a0a603848f341df81ee037c83d41d7816a267c00f89751a96549c45683c103ae20f20edc0f101be3ce20e4c0b5133e007c4ba8d4b039204740ed801f022e25d20edc02103af032c33e41d3a08e03848dd41c9935e0fdc96881d715c62cd209ac5e50d761e6a05ac1350b6a007c4ba86bb016905760ae91bf0eca47b20aec7630ec246f205ac135016a16d400f89750b9e578205ac01f12ea04d405a83f70b6a26bc96c81db25ae173c44b869d0ee2004400f89750382123408b846100f20d2423f893b085904d609a81ff137e08d209ac01d07ee076c09a87372b36007c4ba81ff0f3a07f415d9605101a484c07580f1204a3e4c02e89ce826b007c4ba81ff046a29dcaf3811d2652273c1fb81db02ee295a013c01d2b59007e00f83f3004e4fe400f95eb004e14b40ae81c903a6537cae9841725ee04d42bd92eb205608743a6879d1f2a03c490a41d3803a07240ae801f2bd60cec01381e529be380409a81d303fa0ca465c8c050e761c84429844483a700745a082a716bd04d609a86fa8393057400f95eb07e6009c29682ab137e1eacae9809f043a1d343ce921501be03c484d92e11f290576180801f804e26e400f40a9990232545fd86650985007e00f80270212074a00fc01f015207240ae81df03fa325c6408b3317f60b34ab486ca83bf009c054801f12160aa20aec1c9003e079c054815d0f2223120e4c0270152057400f85b511fa0fdc9b3957125a2042c0ef415d803e02a42da81c902ba1e6c6a382a903cd05760548027003e242c0ae41ed96622c1459490d7164d079e63b8c6f18e2435c5f741df98f207f40f68b3083a7007c0ae41c9804e02a400f88fd02bb0aa463c41158ba2259a00fc01f1372009a00fc1c9003e009c054811502ba074c391839503be4d9c2b38ba316722c540eec31b03b9077e3918777072a14b43a6873703be26fc08481e7065a1d0c2008c7d1e0e306415c8cea83cf30041668ca483bf2ce463e8b6283a702a401381d32b661ac45ba41d383a632d45ba8d0d137e080418d8c2883a7242cab88b1516720c6c12d415d83fa0456013801f022a05745a389bf021230241c58cba82bb327419683890f9a02ec66141158152072400f88070a5a1d3408a8cdb004e02a44858b46822b14b466d81e10b6a0fecab895e7265208443c88e4b023a58c484d818503c6037c876401f83be009c05481c90826007cab481e7022a4d9c0ae81fd16a22c5486b8b5a82bb04b42da815c822b079c05481fd0e460e54ab486d90b6a2d8c27d81d30aae16944b9836d0216045445488ab0e824e2c96887ff109e1ea416d809507ee14543b58b15059a0ec4b6941e7804e02a4209801f2ad2093a0efc1c90152077c0f393671812330c86b88231975079e39183e1004e55a42da8257199630240e99563021622a4455938b25a21ffc16d809507720eec1d88bbf1a423b14a01415d922205742c287a283bf009c05481c90826336c00fc5b503820fecad9957104221e4467b801f1aa6169cadc41c9815207243bb879b0c8e09740ef81e70e8607f459c425d83be201c0f3c0a90a5a077c3a681c90eee1e6c2da872325921cdc09693672bee5be40f385e50b0a148c25784732dba58c4b1d41c98392077c054825d0f3607f43238b7484bb009c48595b303fa2ce412d832716e5096e1008b628393077c403852d0e9a02a4013825d0392326c12d8b4484bb242c5a395b3193a1024665425b87120cb42ed87cc84030b74ac6859a83bf096c01380a90402077c3bb87370f360e54391925284b7009c054820103be1ddc39b879b03de009c66c85b504ae1ddc6048ccb0d1e0b1c0e992c7177e042c35a8ac127164b4449f83b91d89095e1fb92d10216074c6654201882655a42da95b3025a076cafb879b077617942c28523149a18c439a931b1209077e054956904ba2dcc12e81df015255a412b8b752bce4ca43fa810b04b62c54580820116c5095e01384132ad216d429681c107ee0aac96b92d925a2095c0858b63072a1c9415088950ffa2134b5188050656168c4758b4e8543155c39289a5160109760fe81df83be56cc66d41df9996077c392855719b64ca4af3811d2c2a009c296825d127e104c76295f107920cdc9c1876c84bb02a43fa825b07f6009c20985b50a5a07047258cf70fc60be44cd938304ba2514639924f0d99096e013852d1582096c49f80771d8a57c425d82a084b7009c1298ac12bce0fec3b884132ad216d429681c11c9633dc727891b07a20c0c4cd808b270614242cb95f30a8a17746c5847a83bf02a401380b525ae332c3928cdb0a5a095c12d80130382104c1fb82ab133626bca85876d2632077c39c86cf177d095e2099683276e095a054c0a906dd0b2e00e8d1a857700745b740a9804e26e405442018e4a155c3d641dd87c2108410086c4815300740ee80a92cc61ddc29682138f3a1d3410e92548403)))) (q (q (ReplayFast.packedGroup 6 0x1b6402445c1a892170492586e724891706a2485c10dc2490a2e0c6dd2891065e8798f75032e48b22cdc59b19e116662cc8cd8832317040d58191221d170691e819321ed16a62be94ec87430e845a445a78d9248aa2d1c5310a66445a2cfca2517b1125e90e9231092e3faa2cdcc490d82338a2ccca51188115fe2bf94988b272cd45f94577992a044456e414389fe141c0a145758d8232a22b9c80719a115b62f487d70bc515ae2a08a7f0b2d04860af81212bb915a69ab888d28e10ed61f081f30769159e0fc82ba87a32914a6943ad875a07cc1e84565892207cc1d941a59f563fac0d2900e8ac717bcae6455fa6e21ae228bc92d012e2b421c3cb1d0a2e1a441c3451798fe33c227cca990d1e2b3a276cb1316121a3c5a744c38fde2d32244ca9f15d62b32214c3cd00020d621ebc01f0bca173c4ba439586260c241eb433d867a08bc0fd90d705950e3618683d286df4b643c6426f8abe1012132c1ff06de13b428b838d071e07f413281bf0602122400f94df098625d413785ed09b50dbe0ff855f06de13e405b8395083a0cbca14878d266e10a21b7c1ff0ac60e541b7456383fe081c09a801f025626a44ba455f874207fa2adc8e114c21b9437692c08aab4f9499984e08aa3154416d401d803a59ea2a2c01d0ff102de00e80b68a8700744244523803a566a28bc01d2cc50e3600e838c873b00741ce4515803a2e3a27cc01d148113b600e8ee889d700745f444e7803a2c82272c01d15cd138600e856489b7007461844d5803a2ada261c01d195d12ee00e8a5c89630074682449f803a3442248c01d1695122600e8b368893007465c4445803a2fd2219c01d18f5107600e8a2c883300746434409803a323a203c01d146d101600e8a68880700744f343ff803a299a1fcc01d17fd0f8e00e8c2287c3007458743df803a304a1eec01d18190f6600e8c0487af007461043d3803a2dfa1e8c01d15f90f2600e8bda876b007454e43b3803a2b2a1d8c01d15590ebe00e8ada875b007454843ab803a2f121d4c01d09d90e9600e8ad2871700745e64385803a2d521c1c01d19050db600e8b6c8697007468c433d803a33ba19bd1b122ea09b4923432b80ba395a194c0c10e010c0e5428207168d0ba6106941c85cb021cb3a42db8b6a4bdc01342c78b9e2392160c5d1275636dc2ff42bf8c464f6a154c7730eea00aa153c2a7150e026c54742a7812e5142150c6291b390a561db94e284cb007455b82071931097600e83de849f1aa4b3b41bf837e01dc0ed4237803a0ed20edc01d15d2081c66b40e783b6039a100c01d154d06fe45f8077036304d40f982ba80ef072400f8295025625d419895d3135e027c4e7856f00ee06c20d0c265057e0b047de41538b6a371209ac01d15d1045e00f89752c0a0b94b01410183de07f407ac0f516561c8459840f58e463172073cf6f01b2414a013c0af004e007c4ba85cf0b6a04d206ec0f5022d02be0e4801f12ea4ca406e80af020250f4b0240af804e007c4ba85cf11ca009caf380dd035e0fec99485b5003e25d40e085cf0ee22fcc0e49615273a165c28286d11c9e022405780e702a5045e6398d63248e1d7c96240f58e3e21bc6b192b10eca4922073c46d19c102be0e480272bce03740d793290ee20fec05785b51c9e022400f89750b6a2fcc0e481c1010611b42a783710b6e039a06ec01f12ea070401385cf0b6a1dc45f981c9265258549ce85970a0a13e4af387f12b660fec26b81a101ba198449d87390e521a1c2589479046e0ffc07a88f1022e0e5436541a1803e25d401381c92c0a26b436841179176108440d888f0dea07f45b940f5968e31e46658cbb1812336466183dd037d039e5df81fd1601037600f82db12e9009e0e4801f12ea093c01380af01ba03d400e80e702ee0c0a07ac4751b55039e00e87372b36353c17482a92cc6484c0b5825d01d6252cb2d80872049037612780270f3a02be00f89752bce24ec0d780af1aa60a9c07a40af927602bc38182a7116502be49d80f4804f009c09681b8804f037400f8975015e072407385ed004d039e00e80af2b361cdc06e824f03923e4c0ea86750402550cae491790502096c1508405058e088c07340dd8f3a02beaf3811d2b66093c49d81c926520fec2e0801f12ea02bc6a995b92c16493c39c802d0a0a045c52a893f28060f4438280dc815f007c4ba93292bce0474b0a824f127607243fa83fb0ee207043d087030e1219d43348899116600ac28287110e2a045c52a9403107a02bc04483d50342572447380e107490bae07991e685bb0074602889d19a9009e12e8026849f0ca4175824f003e25d4041820105ba233c15442dd83920ca4041879f04020bac16e915086530074175824f003e25d40db81b902d604b4181d66305510bae127879c85d3007410087372b36453c16ec25b03fa0a82127c24f0b8256cc6a995b90c561ce41fd93292bce047400f89752c16493c0168117039224fc368850514aa1fd416d81af0106080487d906522a2078c12d424f803a1e8499495e7023a042cb0a81c90fea0fec2e0801f12ea2864043960505b606bc041820105ba598412787070572074a127c01d049e080438f95c901ce0ae40fe842106962c3a16ec01d16820a8481e42dba6525854af3811d1432022cad985c10ee207040db945f0902250c23f42c7803a) (ReplayFast.packedGroup 6 0x1066154842c881716a465e43af802623a20ccc5a50b5a0eba0cbc199032d0f969a189070f110f864e489772bb625c21d3cac303e62d0a1d2cb3b03e62aea11cc2390a6614c4876436d8b46443429c92b085bb439411c853523b90b2e88192750a6a4a1a0acc8930b2d02e605c8af915e502e605c80bb171505460a884d702b229ac3cb85e882b305442718a5882a314ec1b287f713f602dc96c8a170b6a05643ca82112bca56bc535897502fe0c7c0a890e682b302dc27780b725b2285c536815914d61a3caa0831f07ca1fdc16587c723c628bc3918ea723cd0b2e18f89fb012a28841d387e70fe6102c52c4159816e4b6450b87f702b213cc06589f105962882166c4f314d50b2e184904884cb129c9bf425d89da130a0c6c92d031908de9d781e583ca08dcae983f302564b741e092cf2a41079611b825d06020cec0ff81fd03ca12441f0826505990976180801f12e2574cb0285ed0f9d08de1b682cb06020db411b825d05ba435c10383a486db0c04117952f0aca176c3a8836c8767156c53083b30bb1101e8598bf28767298437086e724050e8e4658a42831b063460843a197e210621cfc321064a0c3461f436b8e9a0372191c1b9033e02da0c4c1b303110c4606685990ae64ae20d6cc592bf906660cc81ad18b50be614d87c506fd0a9637182a485eb0c8c1888b9485e7126491f41999efe06647a2429da2b23d5417c4213863e0c941e9419ba17e066c7be41478e422d4a084c10927361fdc98281098db202bc3bb8971014e13c420b810925ba3c5c532874d043a01fc060836b275a15ec2c384bd276211a4291873709aa4a24299911e8213029c27886d9015e1ddc3a6879d043a409c07692a8814f029c25c84f12822051c084821284df4bac9d6877b074200344b44147814e12ac25c81c30ba6051c334845f05e5051e350829d028d042605384b70d521a94278848f12b21fdc1cf87f72dd61b6420b821d0e9a04240b08033146602ac00c82b12c1e24cc17c888901060a4c1379249238e487c98388ed245505863a6821d09cd04263a6821d2dd64564a5d82fd1466139a053c4f1014e04248ac81610fee0bd403486552dd505860b08109014e13c443082f482c3084c084c1610212029c2308881127e0e8c4ac93048747174c488878c82c3029c2e984172d7904262f681610ba204220b0c0a709e20bd4009800702c222f217ad4bb2a0a4d6214fc5730636307a053c29f014e13c420b82f5074625dc10993ab0e9a1a9c20e84e68747105c3fb93a70745084e36c80af0eee084a1d1c3a108990bd617a829f022a04261d9821d0e9a042427882130f8e0f7c24987370a464a9c07b921085eb0a7c2788007089600ccb04421384ca084a14fc4f1053e294c225847a85e70a7c2788c4714a50a7e0198a52814f13c433a80a718ce294a14ec2a92d31029e2788407122a13c420385b11a5a174436c86750e1e1c2c1d189c90e9a0b7c06180c105ea0bcc469829d0002029c0bc829f083b15cc1069432853f3e2c8e392492336183cb87922a814f105c053887b053d101e36c86750e160e8c3a682df04de087491b91c7245649247c580e30c1e418cb8782f523350e8e0418480853f105c1d081f105ea28cc72d829e8743387c44880aa873f352c982426f84de1fdc3e3840707120e4c20e40ef9fde03bc91b439187420e8c1cf839114610e861d089fe81ab035407180ef1f35130626084048d17125c7f184951fc90c063bb8301015e1b6434580490d2f1fdc982468b860218ee15d85c583f21012180c3012a5e1ddc2e280ae86030c040d845bb811e16ea2edc7c70401109e11584268bab560cb4244bb89fe221a20cc92d1555100e79485351e2506260c480b687633e747cb85331f41007600e8403083a044c25d401d803a10641d840b5abd602d217fc48d0cfe0bfa2e3c5a90a910f7e45f83de89cf139c07880f323d1139e7b880f71f050f7e1ef81b089b702f40fd437d865e10341be43df933e072400f95d312ea027c2b789a084b70fa4a69422384b602ec1c5838304460f7a224c7910c750f762ed8c9487b3083420242b9a87602da057c2b9015e1012165c2cb07b10ece1d996fd0ba90eceb7e83dc870b155c4bb42cb840e2a82164c2c909ce02f41c240af86960b2c05783b32b86092a1d9d5c30b8d07de0fb830907f20e2422241f789b60e240fb40af859602bc1a5425d8892081c1d940af84ba139419d80af03b513961f7942a84bb570c12e83dd8602076a12ec0af04b90f5627880832ccd0db627281f306d90ae6345943a812302441ea4235857208d204dc92d01360f72345c34b0d1610aa349c3e10fee2a82345c793059519f655f89ce81270ac4b07809305f24c6498d86c68cf30e1c1a3467188ea0372331ca1d16d118c63928ade8c0717ccb9745ff9a2e516a2edc7230e4a34222ecd1f90dba47ea0d0c1a12c2d175e2eb85d917062f222ecc68f0d1a2dea2ebccf117021a4c5ef428d8bae176489e828d22e51766143827f23f1175e8e09243050645322eac02703b5124622481fd0921145eae980268137026c04b83b2831b0adc28b418b8316063484e81992151172e39b85cb24691736218804325d115de64a810d0aed172e10681ee89ab404407692908833043c20c438d86120e32203c4d50406101a2e3c301004d155628785548b8b)) (q (ReplayFast.packedGroup 6 0xc9c0f744038e8632ca17cc2f906420c9418b8c0685f30be418f832716f10be64a48bba853f076417c93a7008d0a4645794c52c5907a625681fe83b30a7c2f680f701d6037c078841709920f7c3fb92dd2c7a25c40ec81e908060a44b2b81b701f2180c9a391591466148c2b28fed08ee413a201c109043a1d34058901320123edc201853308da3ff20ecc15b02c6042410e874d01623ca40ec8fa689930a7c2f68977003e076a14fc5ed01ee03ac07885512ad204540238cf90e9a0a7c261c573040e21a214fc4c3006613d47c140478ba2239402342558e5a3c7c78d85311e51011e2f68255008e25dc4e4842a84ab17442f695690fe225c426493af053d011e08a85510162002c48a80c110c2105c2e880eb01e2182c12a82f925ba243435a8f230bea175c1928489039a2a5c0fa804684ab03c407585510162245406081150016182c78f852d2ad209547aa8f1b0a621d3479444c98aa202c4296956901ee03ac3a684c389ea4022256c321040e2a5400f82db12ee14542f695c885f30be419384ad05b60d2a17cc2f905b607fa17cc39f087e012408a8a49087e130c1928a8d172e0e7c2f689770092045448a80c110c203ac17c44c3873e10fc2f689770092045448a80c110c203ac64a8ac305f3073417c81f5139512b6193832108cf081c549443f898610fc1938459840e2a0221fc4c3074e0ea61928af685f30be4193832117a50be66638325176d09e6253848c809f12b4442404d809a115c7a89139035209e2026d13108ae3d44027912500a244d432e804d21a644e43b2875f22824dec8a14279a2721a04265913b04f219d41d4427988ae3d44265913b0d42115c7a882f9226a09e405b8459099644ec3599139226611ec01488a1087e13bc03a91410ce61a943db850b0d310be622c84cb2276193435984571ea244e42668e0d08ce44cc01488a100ea45043db86250e22216c01584e10a16240c35287390b660fd499391650a8e112429e82f90d060dc222cc2690753451422b8f510cfe44d413c80b7091e132c89d86b30d36189c23887c501fa1b6437e8459227e20c426483a88d3744d422b8f51226611ec384843e8d33216c270467f899644ec22b869b1ea116f601d8d57004e560c0a2445788ae11d43584457a272115c23786a888af44cc35986b701fa44e489a84790d8616f489f84c908ae20bc9a0867f0d3245043ab843d2286451441c913c8d3319fc89a86b708f21b0c35980fd0b7a44fc26484571066216c89886250d6644e40d5875f09c2450c8a2850b0e22521c39987910d4919fe89a86b708f21b0c35980fd0b7a44fc26484571066216c89c80830ce644c40d5875f0eca02dc27091432282451428589c9058e1a922dec6b708f244e434c80830ce644c40d5875f0eca02dc8a19141228a1c442e988b10cfe16f476d87328d3344e434c86b70d7e11e2361d1390c82192489f9125052e44c43b291410d7f52348a246b9810e500c52980c88d6f44e423b86a88d671ac489c852d0d6644c43b2932722811ace89c852d228652b429890d3119a44d2265c4cb22711a6e235869a84f309e4899869b08e21ac689c86a9a276132e3b3913088b3117422c86410c92132c89f912520761bf4a2b46a58e221a949a346a188e21a6a2e3c5cf0b8d09e689c82790d03450c3af913084f31154038843b08fe193423d827909ea00a4028818722721334706843f04d219cc450807522821ec43db87112796216c01586a127be117427091250c82142c89f89030e721a041fa837128191a8689c852d0a661d3c869837728e510fe22a8071087611fc89c94870d3109e622a8071087611fc0148051030e44e421f882110564f2c3dd947700ea450c134864d04f24e3c34cd1410eca44c213cc45500e210ec23f9139279651dc8a1826908f6014437f913f0c82117429990d322d6449413c9130887f1154038843b08fe44e4a2e914108f6061c21f82690d321a82352c3010e711a8631291390cee521c2fd91430a6251dc419885b09c2142cb0583010e6510fe89c945d22821154038843b08fe11ec0148051030e01d43d893cb28ee450c35084f7228a123c220843f0c32142c851913c8d4344e437f8705227e44f432086192a2a117234dc0f301f91a6638491448b4f1a642d392210a7249022d3c5330b4d19f633e9111031e3e1a33ec1a903263d2a32ace7326bd112627a84488c1f080c9d143d78b6a0f5a2edc7371e4d082610495628bb313bc9d845d38e2224f21d4c84b075116b62a7846d0b2516962f4884708e61614a5c42ef87860bbc14a45a3838e0714305457b8b9e17a42f2846d24a1135626a8a6e8ab7173c23984690ab515967fc8fff0a663eca2adc5a90a9512ae0f984aa874b081c1d2453b874a07f453c4517957a07f453d44ed83e613560fe8a8c898707f40f983a7064a2a3225cc1fd03e62b1a25bd29301c2421a255c207167d0e7e255839f06262e22255c39f1775126661c830d176d124e35a8387031a3f62225c3df045d106e20d85170896007c97b94df12ee15f42bd81e5280e19f2248c41b03b50db65198fde85970db4165429da6ee0a72160c7f7057504de09b82c086b30fa41ac4381830e0e02194c3291229112e20d8026857f1bdc15f42a18ca20a82216c541138910a61df84288523104c148441d800e254a157c2a9055d) (q (ReplayFast.packedGroup 6 0x28041868a1a81d303c407b8f748177105cade81f080cf019c193832115fd023607880df01ee3cca012c02503d2003c16d804701ee10fc25688c509ea0954046871f017601e44fb94030a521bf417e40bb81ee037c07896cd1e661d5c4c384e7058e1d32046c1e9001e011c16d843f09ea03dc06f80f1004a02343968f32811b011c0f4800f05b610fc27a80f701be009403c940320e6416c0ef87670ebe41d4046907c804b07a400782db008e009407580f7087e3ffc7f287650ece1d7c8039001201202363349164804b13d421f4013804a0c9c1908012804b009405d806787522d0a012cbb5064a32fa009cbcf01762bfa007c08d01ee03ac06f80f1001e3c447d08f9f08ee3e8c7cd400f804a06e40f4808d01ee037c215800f09de0b1c83982010e9a2724237885f20f9003e0f4800f004a06d42d180f101be03ac07b8067011a004c9d780470162560c090818508de11dca0285c6811b07a4012811b001e03dc075804701964cb49ee93791c3a500c20792dd25ca300c11d93af037210ac21181b5077e061416386b5011a03f47f2900304fe175a046c5cf08ee11cc2ef85972c26150439b80dc804b011c0f481f501d2003c9d780250196031c207808d0521009602381e900ce07d407494031202003c07b80eb01e208bc01a80cb27ba4de401287c70bb20512012c42b0f2a10bc01a93af2806032c9ee9379081e4e9c3e3814508461ad43cf83bf04ca400c01285d684cb16bc23685dd2e06165c3a689c90a36358c165422f83d24ebc0238f171e4213bc0658e1d081e4b9496e8c030d6a08ec1e28f150506175a074c06701ee03ac06f80f103d24ebc074822f1a523c4479984ef024202c2117c0e903d2003c03393af01ee03ac06f85a3085e10ac3ca820109de11b42ef85dd024202c435a8213076233841f0412183d210ac3ca80df211a417c09086bc8403416c839876720e903a60f4800f275e03dc06f80e9085e14a423784770b52416c839904320d640c4a02868904e614cc30b40e983d2003c9d780df01e203a4a028f3b0ebe3cc20fac06701ee03ac06f80f103d207d400941f7a11a1af482f4013802600443058f111e6613bc48e41f580ba01940db4067801e07a41f683d72bd607243cb93f90425003e0418067045e07a477a842b01d603c402381b703720a6c3968065008203fc00084c91e2e3c6400781850bba177c04785970a821d7c7944067845e07dc0f4842b0f2a3bd49d780eb01e2011c14b8067036e06e4396954501fe550469393a70f8e06140fa82010bb508be0fb81e91dea4ebc07580df01e2011c1178265052e06dc0dc8d2b00d603fc01d9545030a103c9d387c72a4e07d40a2426583ee07a4132955b2bd604a40e490d528e5099602381e901e2037c07581f7045e3bd49d780f701064b3c0db829b1e66010407f84ef08d602c448e822b030a051409088b68497092c3af875720c1092e84b876520c508be0418f1083ef384c74e81e9052606dc0dc806b008207dc1f695eb03924fe4687824283ef07a474e8293036e01ac02381b901fe0614020822f274e08aca1b81f7028908be74e8293036e01ac0dc80411cce037462594370f8e090a100c0f507ba07cc18f8aa083ef22dc9a98e1282431d3426985cf0b5e332427f8121110613bc44341218e9a13fc66493670b5e134c2e78597262a0f041e1812103ee0994252829483ef0fac44394e505aa022c48e883483eb04c42d7840f0b9e22b45f984ff0b2e07d49ce808f012507a611786d9071a02bc3bb824b03d20f7c02380f101be03ac18482011abe04ac0fb4309808e0c240f4438d845e07a41ef8047051e0e3418b82011c2a0eb21c6c44b03d108be0f483df06960c7c1174309881e549c0d8424b808e07a4225831704960a3c0dc80830759092e02381b10db202bc3bb81e901d6037c07883df1abe0fb4a6081e527f207da0f4c047049607a2100c3b5061208020fbc3df008e148c39b81f704ee3df48308fed2a4a0e3222cc01f12e90e9e1d381fd08b109e6045827885db00fc257940a8497092c03bc07705b3009ca6f81e484ab5abc0f981d9951a0c345514047841e07649d784cb0106076410785d10fe209544b89569008e0b641878321170e2e4c27a873d18fa126216cc047188207642a8830d151a1744107891117661fc45de83e7037a09544b88bb50b92121427a876f03b2083c2e887f104aa25c4023873d05da126212ac1d90ba2083c48887f1099655a42a880470386580c0b28d4b2c0a0edc1e183c71cde20341728255099a5a1c27a85ad118a0b6435e870309d614f41868bbe8a7b30dc61a84dd13ed13ae2668d4b0959126624c830f06422e32266c0830997076410793af266255a42a880470e9a03c406f80eb09863ca42738f3b010e13cc73780ac899303c40758f1e872b413c7f3432d9fda40443b3901684ab16bc27f95810b76165a107c04704aa2dac1078c40853f2ea41cf4255808e22fc5fb8c63063e2fb2109c86704262fac18b8b9084270c241868b8083b3011c0ec8277061e0f7c0ff41d9808e08bc184827680fb0d2c1ca831f09d5011e0f081d9008e0d2c18f804907be54bc3498213088a4fe41dc83ef1c160f8c1fc832d0712592408592ce808f0a7c20b9603008e0aac14e8115117e25dc03e80f101d6245420b96032ad21d3412a41ef87ba) (ReplayFast.packedGroup 6 0x24fc10f81cf12c620340b7843709520a7423e80a70722594c4e880f3019e07bc0cd40f3a37603cc7b140b5811a13bc1f9808d293a0edc2e893ad01fe04dc1fd882d0776082496c85bf0bce0b1c108408d8fee023409580b50b6a045a095c08d0fee04ac0cb41ab81c613da046c1ff0fee02340b982090355087e2da85d1014a24fc253896301fe05bc21a826e835706ac05b4137a70e146409b41ab835646f40d48f628357069c0d58f66842312fc25e848709be3afc52d847c8413082402f842f11ae4e2a104c5d1292e4eb402e83b7299905ce0b981ff0fee0b641ec41ff8fee4b6410482b902571fdc0e4812b03fd082610f821125b21fdc05a80b700e64b5c1fb85b525a21fdc05a85d1041225941c88f62843f1fdc05a92d9016e08345df421187ee1fdc4b2800684131a9c21781ea840349ac468929483f7421c3ac9084825b09740f981f9021a04b405b41f59d6a22d20efc4ab0a2d07763188aae83b3173c42288db0d1102460488596837f17ec2f7823107c906762eb834682eb310c6508247178505b62018d148237125c179868a821b1224550869109f1042e56f810d01df32240878aae8187432c0ce923a818302c4b5a8a71024102f61f78422803b1cdc00e81412199004e0618a17002603bc52380c114da0f6c0df89fb017a105420285d1016e081c9d6817729b227ac0b68a63131a24fc517949d0216167410486870d1e297c1668450818703bc5238175016d004e05e8405037e27ec0778a47016e0c9c18d8013061e29ac50b8a21049e0ca2060c0ef148e06fc4fd80bd082a10144049400817b101405b811b14d606fc4fd80bd03b2030c060841701de291c51c84010ba2081c9d689eb014e258496c821f071e248c5368a17145e051c0ee411b837e27ec05e81d9082e03bc5238a39080210142e880b7040e4eb44f5896125b2087c536811b142d076651c80ef148e28841878401080a02dc0ec838f03be0844a0041df880a02dc27781bf13f617440778a4714da0f6c210881725c625cc39e8a5e83b329ac20280b709de03bc5238a21061e296460580cd09c6479205ec1d9017905d696c9400817b03bc5238405037e27ec2e880b70b622454a4b92eb105a288420a820713d623543c080a114b205d405e87bd0e9a418a0ecc405037e27ec2e880ef148e4bac20a838f147106fe0778cfa82370c7451740ef880a05444f59421080a26b405b40e9876e5222057c0e901370f7c05880e30136020c78b409b83b6026c36c80ae81d71e4c2d0409b81c61ddc07481e907be0794058809b1fa603bc7ee955102360f7c04d80b101d613f4225411b8706137421940ef83d20f7c04d8fd50eca3f3a071c1bf01de038c27a84f103b2046c1ef81df0fee0fb451f8d5f2b86013429187370446414c9fc80ca83bf1b640fd80af07be026c058844b21ae10cc1d584fd0e4655447ee41d983b24c140ec80b703f20b020ecc3df046d06fe27a84f1037e07fc10680b7004e04ae095841a837f13d40ff84f50921065e0f2802682433f5c7e787671fa903be07784f109ea1b640578777067903be27a80ef09e20f7c08dc0b703f21a5c15d40ef89ea13c415c84f5037d03ae1e983c90756435c1c540e389e213d40f480b70ace038c3fb84f109ea07a4074d425016d038e27a84f103d20ae2067c3a311960c7c50740bb820e51fa046c08d06360c845c2408d977e0c5c60440678b5e256c974401596ba24ba009c047000e004c28a9687132e00540ec82030235004e0238007002608d43c680cf0091004e00380f701d603c402388610652002c00980b7040213cc033893f1e3a14aca4e4067948e0c8410389da802708341018ac7041a080c00980070ba203dc4c6890b09ea26741c085ca80270be447e808c800f0094003801309de13d405b82f9053e083410181f9011a23f4033408d951a0c945614013804a08d41b782b8800f00940098515046a0aac00389ab2851001e01280070d4e03a2003c025002608d428a80072a7a3c5a003c2ab073a001c76a8cdf05a60fdc3c64013804a023400980bb11ae03ba06ac1df01aa14d429c906c81ab25bc81740bb811a01740098977004a0e440714013811a00942e78013089202ec97a839101aa235c02f85fd00c6153c07b83450d7a31644fb40bb8026173c04680250722048404288d719be14ac05d803907760aacaff957926ae03dc90c80fd245a464c85c8fe504d6143c15382bd12322df2090c05d00be097c03183448177004c0468025010a00e4aff935701760bf417d84171c3902ee012808d11ae0e4405d82f701a902ee0468013004a021401c95ff26ae337c05d846f002e235c1c8935f0caa518409086f90bd1048601c89ef03420b5c153868b16f502ee01c95ff26ae173c5ee8345285a105c17d86fd0bd1004e2e7808d004a0be414f82ab032e004c04288d719be2f741698529298a0edc17d401385f20a7c155805d0176004c090419785562114230845f11ae337c16982d7076e4dc498f408d83ea023407b8197033e003478b41f583ea173c01280b7122208061008321064a290a0fac0f712ee00941c881f4840333745034121804a0e4407b905a81d30e4407440e38e9a048483180e3246d07d63a68121246d03be012839112ee1d3409080ee83e30cfc86441dfa0e2421c29990348243289419088068237))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe05f801c8137026c00e405980b200720ecc1d900390d2e2bd801c8693156c00e43438b4a007219ec3d700390ca6b81801c864f16b400e43218d12007218ec5bd00390c6ea5c801c80cf019c00e431588160072163c2c700390c469a2801c861f52dc00e430d91de0072184c5cd00390c162b8801c8603164c00e42f7ab5e0072179c4d300390bae203801c85bb16a400e42db8afe007216cc84700390b562b6801c85a7555c00e415382a6007208ac11500390b3616d801c8597242c00e42c992220072160c64500390af64b2801c8577243400e42b992120072152c8e500390a7e223801c852f257c00e4291860a0072145c8b700390a16404801c850717dc00e4277929e0072139c647003909be218801c84d74ba400e4265aab6007212fd70b0039008e011801c84ab5c4400e424f9ad60072123d6f90039090eaf5801c84732fcc00e42379aae007211ad541003908c6ae3801c845f55a400e4223a92e0072110d3af0039087e664801c8307060c00e421da166007210dc7ed00390846a08801c84131cf400e41ffa69e00720f7c5cf003907a62d7801c83cb174400e41db8f2e00720eac7950039073e277801c839b17a400e41c98bc600720d8c5e1003906ae2ef801c834f177400e419b8b6a00720ccc5b3003905de2d8801c82e73d548ac82fc82df0ef400e41638e9a0c420b0d64d1329054628681de826b32545448ba11732271c5cd411d89aa04261038bbe81e3038c00e85890b021f6c2f240e78406043206bd0af216a14c485540af939e02ba067c01d07ee5652057d2d7003902864e9801c812b1d7c7c54073881a4b7cad3404d812a013403980d6812b23ec145831480ef2fe4a5e407384da0a147ac40498e1a46ea022d1b704da45f200ec04501c601dc0248135040610140398095003a352c0b0407380e6025602481b080e7011403b8049015e04d4101840507be07a400e8d4b021209dc039809501c208743a6836d20a902560f4807707be01247e98a3309b64122039c203080a01dca97801d07be07a404a80ed088a0fe41c491ba80930124050807300ed012603b807d0092033c39b8d5f0b89033e07385c500ee1fdc03e8d5f019d039e4dc8076814310140fc8049858201da022c0a1002601240f4804500920d2c208840f01960b24066854520a102860fc82bb00921fdca124087835e591a038c1a921d100063fb800100e2116431d4073a9be0f7c0f2404185360a8c02090d480e30a3c000807d0fee01cc0388d5f03d20f7c0f281ab0a461cdc1754071816e01c4a1f817680e306ac05b80711e2e58c4a01817680e7021c03994c10fee288c00081770809021e039800102e61012039d35501420fb43c080710ade06da000c07302a201c422c85b517e60f5c0b7800f0bba1e5caa0955b0076016408e8d5f2bd601f41f681c1036e1cb40b4856f02c6022435a873700764e740388001078e103c0e880cd01ce1414216853f0d0a03c4229802b048611fc328804d054a021c0eb40f180e217bc9b693950ce653c40eb804d010f0a1406b40018b22165c1e6800101e21524235845f08ca18dc15440738b6a021c16386bb0b9e0a3c03981872a82556c01d807100fa1fdc0cc817314464dac99d80d12c62029c2b08bd6833313fc0cc817681e3312c1a482a90e961c5c05a4087851e1fdc03e89712a82061c0bf874d02ee021c063806901e202920ccc087018e00344f041978aba27220bbc1a901b2069c82e4173835225f20b7d47908b101f603e842a81ab029406f80d480fb26e43fb80cb13721e543c9834b06021fdc1648545019a159c0b7807d20a105be0e4840482c74d54a608781014203fc99d802102d211620acc62d18d104de2838688818305ac0718592817f05ac071879102b202fc9d781370ae20dfc3a387452ad20b1c060821b0e150306060870b2aaa005c276415982d60dfc3a383cb2ad2056436b85f1268e032c5f3905e82b3173c27f85af2c361b5a09bc16b163504ae3b08394822f045c095879b02d606dc2d6808326ea0552095c799022f07540b5857b036d03e68fe91f30ece4712079c1c7038a0082075c3a50a75033e29180ce81b7488c23a9216812f53a42c583c30f361a1406d4095812a025c9aa813481371e5416d4059abd6072200ec41500b2011402c87f7026a080c009801d015e569c1dc809b07aa1a7a04dc0590fee04d4101801302c603e400e4059a876007400981db1c02009a00ec059003a012202cc01d082a011200ec0f301360164075877702ee0072079d54900ed026e3fb807680b31054b01809b08b2016204dd52f00ed016609a81bd01d606640b187770ede1b6420a807707be1b54b2b85c30856456439b852310e6228c4b881e90136476c875848f0a6e016442e80e3089a479c38184c70a8647f2075c0770fee04d407980eb07c60f7c10183fe81d703ac03b40f380ee1fdc09a809700ee55243fb8135082a05dc698849f09620734204407783b6088404680772735007629184c10039033e06581e90592414a05ac09102b1029e1f492dd04565b7c1a19320811b02340b940a584720b72046c08d0fee0294a6f8026814b023496c85bf0fee082405287812a7e259496880a10c0a029cb43839101e5029e277808c814b023410492d90ba216fc3fb83b707760efc41683fb07e653649d680b5014a) (ReplayFast.packedGroup 6 0x20ac42d87a509c248e48b791a904da0852122c6210c3245ca10cd22f2516303c8d2929b218e0da42878ba6818311e403f82db02b20c3c0438221043203049c281ef0392066418285470d7a06d41c0838a818307340f781c903321604182816b13520304138937504f627da10cc1cd044211e422f807f03de07240cc858105b605641878305010e09140d7832704aa1d141389375043218dc13dc25107a21cda10cc02b04320b82138c88b017e0f44059814484ab08840f781c903320c1404386bd07020e32122d2b7071107c624a90cf018e4aaa0ddc34103e1014e03f8052812f4344853836904da2bd40f98a8a80a7036c296818708da11dc04b81af0376014c92c92752186143c01784e110b24d043df84430c42091430c915d29f64a0419d8843049a3fea029c1870a5a036c0d781bb00a61d9c92b4053830e14b406d81af037605ac0b280870ece430402991a10c7e09ec12a821522b61d743b1927d24fe49ec31990a329f64d1c12182370239095601786130fb24df441488770886199c289875d24f649f493f90a3281a49dc36d927880a706bc0c3852d01b606ec3b3916b00a506ee90b92212446155485b409788ee11b40da80972a2e06ec91083492445091612292590c3a4a12122c6130c22496a0ddc2eb071e49d204bc47708da451c06d809704aa17bc1a5846d0a9e038c04381bb048a48848c882710ec248a4851922522ca464431f90f10c1a0d947cc93190da64e44913425588da007430583210b1e0d2c2a781b501c607bc15284770b46021c539937505620dc412886370f0e1ad49d3879a84a30d543c2424588da09141288767234109461a5846d003a182c190858f0a9e06d406d85a3010e29cc9ba837505620bac1288370848b0a1c306834b08da153c07180db010e091431f82b50ece0d948808f9926320bac3699279214621d48b39276837718340f7846d003a06d407182a501b611dc043852d030e4964911910304aa09fc8d1805706ce06eca7f82490c860b7ca209282837700c43ef87e126fa0d8c0dd82290c3e001415b833b250a078c0a287370da241ba13fc46d08ee488c93a834b003a182c190858f0a9e06d406d85a3010e29cc9ba837505620dc43b2928504a309443c2425588da11dc911827f23ad025e236801d0c160c84282858f0a9e038c06d84770b46021c12a809724b249d491191030c4200c419f91a314e64dd41ba82b122aa0e3e3b29284867f09b402b8367067e53fc124864305be0334941433f8fbe4df4114861f06761ce49424097869611b42a780e301b6021c19f8097056a48848c882710ec248a48519347281a489404d8237244e1b6c1bf42b5864214142a79317050e1d9c93c82b5175a1d8c36d927b214649da15ac8e32201025e1a5846d003a182c19085050b1e16342be854f01c607bc06d85a3010e0d943a38419056a0e3c17590a322aa1ce404b841301990e3e30a9217244243c48c8803104e23e643b087df24524df4a958738867f11b400e860b064214142c7854f01b6168c0438a7326ea0dd4158915505d60d2491042eb8ece0e3a12ac46d08ee451a043c1ef043e13fc043831a81b7036c239821e81b700e406d863504aa0baa06dc1ef08d211d406d915d22b60a9460d876122bd036e0f7846908760cfc91080db054a306c1a4c76124510cfe1ce839108ea07bc2348473054a0d2416e8c1b035e05ac46d835f250a430c19f91a2873b1d9c1c8c1ef08d211d493a82a518360e3e3b1927a867f0cfc136851086db1c6c8de969717490d1637686eb25550c1e05580b101160c3a17ec1ef068904be2eb82a71fb100960f7802505a9031e28781de804b07340f782a5025e11bc2309407060a19d437e8307023e00844d481b3108a059478b803d018e0bf4012838911ce02e48244307825e193c3378159039a1bf4653802b08de07bc1528305037206dc2a3871d06ae0db2097c12f08ea0dbc01f8f16825f07bc16e8549060e312c10f81ef05ba152411c819912061934097830702b21d2c38c838f08f60d7c1ae83f12a710e3e50186ac825f07bc09782dd0a9606bc23d836f8c4e0baa183c16b05ba0c82125d61b194d07ee12581fb20b90c060bb81c726150ab60f782ac859f18ac9a342bf89fe0c6a156c1e9097505660e68239033205dc1808383043e05641b7870308f6188c183947911721ad415f858105ba0b6c18281ef036e0b3c15693a705a90ab623d81b702be4cc4a3c82db26a6032c156893114310b3e0af81ef001a00ec0e882cf015a51ccb6f960f26a50c0611c821f02b20dbc0bb81cd060a07bc24181af0602428c1c7838d03d60b941c843958eca1d8c9324391808e27dc0ae93e0871f0b740f78159035e152c1808659047205dc0cc82210d6a4e9c08b8c4b2a961d2a1c6c23902ee0c141c5c9f7071303ac26e801a870306bc0f7803514a607ac489880d02890dfe2338bba82b308e40bb8199039a06e41c181590c560e0411c81770332087c1bf8fe927a90dfe0ac81cd043e0e044d4823902ee066485193d5045600949ca4159837206d411c8177043e05640cc81cd07060dfa1c0c1b9047205dc0e6819907020e0e3818bf9010652f21c0c2390332087c39b81b9036a05dc0ac837f88f2151c06e436f808612ca1b6cf1706d702c404492da826f22e41b5401d826e0072060c0c10039)) (q (ReplayFast.packedGroup 6 0x8e41a181b5274e5c043a6804480df041c075806f0e9a04cc07d96c9048605d40e980b105f206347ef41d3ad9204cc0f481b5020e01bc3a6872b048605d4012824704221e6cb15872f136a149c227846508e2045406695cb0cbd04665fc82af0d69041e0f4817505a616e43cd406f826605d4037879b0686207207dc1cf0629035e0ba820d002501264bb82bb12e101160ea81db08b22724056804500ca1f74aa281e52a5e1044152842307d602c435a8f17001e020c961812f0d66051c0244045815a11641278045037203fc0c2806d00d611ec06b829b1aea031206bc1db049e075404b80c597ce07ea056c00f272901160bf89c905b6017c4c88019018a020c28f96a7030e041c07d89dd04ca07540ed847508de0c6c056848f03fe0c3c05582d12e0e52f497e93072d62003c0f380d703a6075c08c8044815b02b453240f1877e03c20eec0b302ea0b2405b4175844205d40ddc2cd004905d611781750e9a038c023822101d606ec07691e8837706ec0ba822101d6038c0f282c9041207740f0822f0e9a011c7ef41e1845e1d3416682e501d612dc0f0855715c107861038557199507760ba822f0e9a088407181dd0e5a03ac46041dd81c63c5a0ddc22102ea25da0d1c48108f6010c1b7417581c60b740ba93310cd611540024175860a088401241519f9a3ca480c8faf27d2404a0a7c4590049052e0cc8238828f051c26e84e919fd051e67884e319c504ae1828458821f043c53a410b83765c12077c0ef06760444085411f83d2049c0d14097aca6025c9c7411b84162bb2067c0332816033c81540f793ca03dc55a4101828e0772016c199005903de0a7814b14f903ae22c84c3045e009206dc3dd0aee4322060c3b705dd02fe1398415050a1e6a059c20d25cd025e40e96b0810f07cc3d74079840e2b8202bc08300ae014e110803700fe001422a81ef05ba152c0b5805280af11cc04385a300fe01e4002845503de0d2c00e8321036a06ac305858d0b1e0ac402b865b116a0a3c1624057836a11cc043807f00ae0a3c0594057800a11542078d4b00625882029c1ef03920b7423c821d1896152201bc083000a11540f7847705ba152c2a4816b280900c660e8320800b020c002402589720c0a003c1f30219001606d807900a6001400380370cc211e430981ef039206642c082db02b20c3c0e68305010e4e144fb85470e6e4d1c0da833b023e18cc12880fd017e00c460782290fb220a4220836b004900de0f781c903320b6c0ac830f05ba0c14043803700ae088403f866103de03b41c486d514aa581435e86b902560cb202bc30504f633c426e8ad503e62d5a01bc6d90cca13a410a4007800a01e402980db006e01fc07080ed00ae001c35c876720cd015e7f186b920b100de90c876724b9009617387670235001e3b38ff2800b014c06d8007004a49640ac926b006e455c30d921b03de07240cc8581039a0c14043852d030e01fc04b8547036a43f41ca926d0e6e094419d80bf233e09b41b380050faa089411382b7060e3fd2002c0570da61f0c124800505be07840f180cb20d102fe0da8a73148a4dd204bd265012e486a01bd265243600dc2a380978ebe49ba01bd21b036a545c1ca926c804b014c16e81ef012e00dc23780250a91025e23781ef00a607240cc82dd01b6021c2a4854b242e454c8b58903035e467492d835f04da075a003c1ef00f2014c0e4819901b60b74182808700fe001c23785490cd6152c48181af02d600941af94050442077c08090c50a1e49ea012d6550c52009411087c4800f01fc16d8159061e0734043847908be025c0608221000e098c05f80eb256e5814a8b86b901ee136424a820081ef0544076928b234a03dc94c41519f92403480b80f78a1a05d2075c2db02b20c3c18280eb03de021c18281c9033205440ac80f703e105460a88633268e4e12003c07f022a088423c800701ef545c1c64007844226a40da80070a8e4e52060c09708f201fc0f781c90332160c2c081cd010e030495b81b50a8e03dc06e863329f60d3ca9c92f125f103de06580f70172231c19280e123c103de83a80f72099030604b80c102b206bca8b81f5019a086412f80cb0766231c007904c8433001c8f691bf0eca47f20fac0972a2e01fc16d8159061e0c14043811503ea4b0c9d3838902a34a2c0a8929883eb07bc0e481990b0616040e6811f06a60d34158946a818301fc0f781c9033216044d4811705aa4e9c11d83531489025e03f81ef039206642c1858102b20c1404380c1012e08bc4d4811705aa4e9c183821903ea0d545224219828a4f7453240b3882602ccb688144812f056412280c108f201fc0f781c903320b6c18782dd010e14b40c381d9012e151c138827b04aa086428684e110b24d04221843d006245ca10cc2db061e07bc0e4819905ba0764138923922de46a4136821884f707bc6a582d484e34a549178c0f234a44241b38bad174a1a345d7425584e2086412a89b72256436424a836719e2138c64f4271a486491c24a940d0b8233c212ac21904da26dc19b8495281a33c436e91ae8433085424a8201222a1ae48448af506ce46b210accf109c62f0204bc2dd03b2056412281ef03920c142968187166a29540d7821904aa025c2878214812f42f404b90a484ab48e48b791a925624aac1368369087108560178443104e) (q (ReplayFast.packedGroup 6 0x9748014043a70a17fc4fb400f806e010421589c908b2560c05882e507d6093cad3874d001e2644052846f2729001e020807f008600dc020845902ea020c024806f041211dc0038057054e24b41d08cf10732538202bc3eb0182108a003c04900de010404180370856075422c8175142617fca7d954d272a0b5c1078057064a0c5c1468007162101260208083006e012403680770e9a003c0354077885607540ba95490e6e284c3e2916100e501b601b80410856075422c8175031a0faca7295a7070604da024c041010600dc21589c908b2180c024800f00d601b41cb878f054d01b61f594390c5d01ae7ef8fd50ebe3f3a024c037008210ac301808303aa11640ba840d2b4e552450583eb0e6e051496186b50c6e051c98c847701fa042c64a83a125a9010e01b8041007211d402181c904120874b79860301b9010e23980418092010402182a3006e021c03b813329ce1164007828903ae2c02024c04100860a8c01b808700ee04cca73874d0fee093c00782890b3e139c7b882ed01ca3f7a021c087026601dc020804900d6098408a8043037101ae45f8266809301b401b91590092021c3a681b900d6003c052406b80d6181a036c1e5010e010401b81b9036e10ac07f81a7030a01b42404087808200dc0db842b010e069c240846322b201ca043c07703720a3caa48043036e03fc0a2851902ce0084ad383eb077e3bd4117840d02ea0c0428e80b126f2024c04a4077808211fc01b915900ee0554231807280ef010423f803722b20a8c21581d5090611640ba8077081e0a7415592dd0566073c05886b527e605cc00785ef025e08f41444077885600dc020847f22b20a8c24181a708b205d403b800f0e9a033423f9159090647fc8c6920d1ee2073c043827d01ca02242088f2f11ba054203bc175019a167c0b680fb064a4caa029c6012d11013668b80dc808b17cc77c4041808a0b740e781b7006e01140dc83cf00820fac9d395a708461d3420887dd018901060298045006e116405881b90b0a0aec4b88661009a18a474180410e9a025a026c1750d6a0a6c02685d70789014e0228585057605d401b8459016206dc0dc80ff12e2198403b8097045e025412991610be6142435a812d0789011601b817500a601dc022840d045e282c0dc81b708b2059cad3954908563bd41df83eb013a02c478b81ab034e165c04a937901260bfa04ac0cb012902760e780a1083a0512022c05300ee198401b842b03aa06e44e48045012f00dc22c8175001e02240b68869199a0f9c6f88b9e81133dc407280d91fbe415401d940a808b01dc21581b9036e03fc01b8459039e028420e80450f8e051203bc0370e9a193401b81752b4e06e40db83eb06ee010430186768083552402040538c9e00dc46481b6806f014c179803703d201bc10f84ff08d611c40b0816f0e2209ba01bc05302ea00dc16382f31a9606e4044809700ee02b432680a7025200ec70e8347013a4e9c04a40a780a602b4326865102ea0bcc163808900ee00dc04b80d329e2029a069c053015a19340ba82f3011200dc04b8d4b274e50fc06240ad82ea0bcc0298089006e025c0db816b1a9619dc2f980ad274e50fc3a580c4815b014c04481750cee18a42f98037036e05ac2b482f3058e01dc04b874b014f01340ce409d821a07cc12e4095819a021c268408980a605d401b81b702be05ac0b481b9058e0bcc04486b500b2029c9d381452a8a24c2044c05302ea00dc0db815f03720b1c179808900b20fac053822d26410226029867302ea0b1c01b81b705e6022421685050e6619e2044c08900a605d401b81b702be06e4163811f03de0254058803b273a090c0e8409585e6014c044846b02de19b40ba8037037206dc0af816b058e047c0f782350e960254300848d0012034a04ac387013a165c0d5842a811305d41638053006e06e40a381b702be047c17981ef05ba0b6c0ac81a30a8e022405683872462025494640ad814e0744a72408982ea014c01b81b702d60b1c0dc814705ba068c32780890a8e05641798d4b298a025c1a385d7274e50fc05c81e120f10226134867703b218a4473405781621ad42eb82a7202a403c3b38fea80a7074c02983ed00b2066c1638e4f046a0224b188265035e392c4fe824303820bcc0f1811f1a9607bc04180570cb60ce420785b7017207da02bc2f302ea015a029c1d305e605d40298057822e05ac02b4053815a074c17981e3000a115402981b5003a00d4069c1330289014e17981d303c610ac35e805303563bd408f8d4b03de05a40af85410b2e182c9bc80d283c7001422a81ef03d201bc27f9455065206bc292405380a6074a0f0c59b17c223743468c6483af07cc54a41d3858e06dc0e9847f0a8e05ac05641d3836e05ac0dc811f05e607bc0ba87b9008603742b7854103a6071c0f482ad0a3a092c3a980d38116417c0698a1283a7010c625845282671f1c070411f8b0203c411c40e1aa5e090c0ba80872a5e032caa48175019a003c8f891c320a2038406c876723ca3db423b91fa820f021c007874d23e2470c3af920c810f021c08d40fb898a1d0c0b68575186501be09996c9036a01bc40e8a4901f611cc08f82bf03a65c0408341d387d221e4083d52f132103ee0378a49103a0fa409981b52d9207a4108823901f621e4a59899081f701bc40e813303d2) (ReplayFast.packedGroup 6 0x82027c015036d008600981e505d1005e00b8193031e3e22008c1e900de07bc27f821f01e201dc03f804f0106165c1638021002215ac5d5402181fe4dac010808f049d020e163804a809f01dc03f821f01c607bc11884ff057e09ac3988083038e07142ca8021175645942fc804f053e012a041c0f103d2165c251832280ff04ec22782be80ef087c07884ff03de0fa40f4840d065e01dc0b8831902760c8a03bc1c7012101d610f80f105720ca432c84ff03de52a41f481e908c20b1c232818904de04ec8b28351004210340e380b480e7075443240718a42149c281806d80665942035c3e906b900a60148041000e05344ba820301ed00a6003817f0e9a0104888819700510096012810e80b7592c0be4059a6f2165a028c0e300a2076c0e6405180a2079404681dc80af07a427f8c3a80a308840ba9418809b07e40094049810201ec0104043aa921d32020c007002500a6026910b039e005e00b80492231005e026910b08ee3d34026910b08e243fc014846b220a014488990ef002e4474320804104d219b4021805700ea44843d893cb28ee1174891852d28b501068778f4d222606a4026910b08d6441407180b7000e015c89094872246153c020897680af0134885846b220a014423890ff2226038c02c4017a1de3d34026910b08d64414028847121fe444c071864b0086005c02b912100b32284140827521b60a8486f4057809a442c071938e802f02dc026910b08e243fc014846b220a01448898269114201d489087b30f624d049be93cb28ee448c00b911b0c3218e434a84410886436c850849d0a160d5c7dc831d1205015601d96f50155013626b81cc8093444c3b390fa8087444c0d48f4c808314e42989112807b07bc18640178cf6005a01bc503063500be4bb802312e10096088811313b1007e0e7821b007a0c1a00dc203020100160c780708007020c00184d702ea00141088177028d005e31585d2800b000c26b8041000a006c00a804129ce009400b916b003d0096003800309ae04ac08e401b8006135c0958007023a168c00184d70082001400d806f002a04ac00381df003e45ac00b9513058e0e1200fc0412729006e00a805f0006135c0958041000e05d48f691bd0e360a1c1d384570dc20b8c32b91f08007006c22c8003008201fc0418007003e1c6c08e8115008647c400381750212046a00fc041002a020c8b593948037001c1668033256e0092001c03300920104001803708da01fc0418187003e006c3b391cf2162143c270805510b1007e3b391d68037007c2968033009201040018015006e073c03f8083000e05d4298804d239e42c48ff850f005e45ac8c2805b0c92006c02a87df02ba1d348fe8365045e52c410b83a70d8247ea02ac02f26821efc221860d0c42186489d91f90482210c19d824d1fad006e29891ff003e14b400381750036116c117882f2682110c306861d0c3247f48fc961f110a4802026c767000700540208033009200dc0e7846d00fe020c0c391bd236e46fc85482572372143c9f286130a5a18f43b093951042209441391c522d647249e5887d0f8252c48bd91c300b6116c2679047019e072c7e7800306760154a7d91c103421274119404988e646ec02091e10ece477a020c033000e01044bb92b708ea0afc0248477000e04ac8ef91cb018e42b2024c175058e051a020c52d08de007c019800702ea020c23a84770082477c8e590ad23a6143c29882dd23d20c6c3e28e35045e077a020c47702ea051c0bb821102560092002c48308f21154002898f272900de8ef91e10ece46ea019c1af002b001c0dd81e5054a088c0f293ad076e00540cd80591c95005602081e5093608bc003817501060b5423680150a5a00da00ac1e502ea4ecc117849b0106386400382d508ee06d411182e5275a00cc4bb83270e7e005402482f5073d01260ba812102ba01240ba859b06da154c3b391fa809324b404c829502361e0c9054015800e05d41bf8cf1002e0054a8b812102ba026408d920a808300cc0ba80070f3500ce0198041008b079424d4025800e0092021c175019900ce0198041800e0cf40124033810608bc003803312ee073423680378e9a001c0ba85a7014a107c1cf4033800a0b4c22a8c4e801f55d4aa68bf90085001e00382a5006e11640ba81e5001e033401983eb2b4e041a019c0410856069c0f2800f0196299401b84592dd601243a6840d2b4e0ee4019808306f100ce020842b006e001c00780e103aa01242ff874d034e07940658a65006605dc2c3957306ee01143268a110b6e02e482f4045808210ac01b80490e9a0ddc003800f01c207542ff81a703ca032c532803302ee161cab981750e9251cc022821302ba03e2024c0410856069c0f2800f01962994019803708b202ac00c80e103aa01244c88073009a020c131404d8ca20132024c0410856069c0f2800f01962994019803708b202ac00c96eb01c227240ea81b501aa051423493591a2e0a42021c74901b9003e01b840f000e010421193a70f8e10ac0d381e502ee075422c8175001e28cc29780e9276e195c98c931b0abe1cd4338400f806e001c02093a70f8e10ac0d3858703aa05d418882971d4e26642b187490ce1001e01b80410856075422c8175001e001c0f281a7028e299406587c7274e1ad40218299040a2a840f986b514e2)))) (q (q (ReplayFast.packedGroup 6 0x8c1328067005b041c355402b800e006c5b18561030e017400c8023136610bc01a852b2a7a541c031858b0052153c16382fd020200c4028810702121aac07b9082803301740c38057006e00b400c964b004200ac2178035027e541c03e858b0d7900ae0c380370032008402b802d00ba017c9a3863304b61af200cc007005a00dc02b8711003601740c3803f00a61cc4038802b0032049c1988b0b2cea04b4066806c805713fc0f4807b010203cc024807300560aa408c407388be1d1c0bd832880e304e41324053807e017402b934718960a3c0038057007e4d1c00d82cf120617c4b5880cf16c615843558066807f001c02e802d07d2015c00d807303aa02345b184a10ac2042495d402d806e015c02e8187005a07a401084ff007e020418d807103aa017402b87111a2e1d2c1478007030e00dc02e8057005a008468b871103d213fc040803f06361d2c02980cf003627d44388d3f02120642038c18705ee03e44fa811e806f015c01b85ff00bf03bc02e403f88e60ff40ea80b8806f001c02f805d00ae1d3420687110036061c039832f0e62227c2c5817d00b6362c00c81c50a0600dc5858265025a10a4041803f00db29c408881a480bf017402b874d0e2200b402f889f0b15017e02e8057005a0fa43a6840d0e22006c0c3817d05e2017c1b98d8b00320714214887f1e5a07542f5402dac1600b202bc01b00ba061c02b8029081a01b4038817d00b6362c0e2833506f60964405825b017a1cda038c06d00ba006c02b8029047e03bc39b406d80ba006c02b802903d201b411f8071038201f4132823500a602d4078851b04f2032a038c01b0c1d01b600d818702fa362c036803680af015c145846d0169015e00d818700e201dc0a5846d00ae153a03bc0710e6e0c9c003805d07d2006c5b18561030e3f44a3f805f017604149b5942d003205bc132812d25c202ac236846f00ce3cb44c5939501fa0d12038c05d081a01c496e873680e3017411b81d5029618ac236816f0e26230c39c402d8e6e493c1f781d5005900a601480070cc501a6003828f12ea287401440678036061c06d401b814e017412f87f700360cec0c38069010227d42728077016a019c23982c312e200dc071855d278e5c04038406980360cec02e825f049e13943fb8187085e1a9c03480870142073c39b8113013a045c0768fac810f01743fb84e50036061c12786a700d24bd412f842f07360cec03b80c100ce25c42ae93a7125a3f9a034c18700ba093ca9e80392c96097c217801b067613943fb80a700ee01a405a80670a4e035423b897101c61574355407181ce030a00dc0a700ba104496e805d049e13943fb8187192e006c97a8121274e02a200dc01b00ba093c3fb82e504be13940c380b5010211cc4fa8527057e00dc07193c72e0203a41d081a48037017420892dd00ba093c3fb82e508224c5402e84e50e6e1fdc06680e90742006c80e406d88e602d2034c1e900e201b439a85010635019e15f806708d20a2a02ec2e900ba061c0598e0104e602fc0528179024a0b2c4bb874d018a157492080fb24790176106812f016602b4059813312360ba404383f5057a4ca4b0a809102a6048c057810300ba0b2c04f897700d2258406840698e9a017411180e10cfa01a407d86ae813f054c09180af013e028a081c09f0aba25d4051c851014611841958c5905f9024610682e90166021c1fa81330332392c1658cb719961584586904a810f061c043940f026607043b88199030e4ca4af380912d1e5b74081869d091a032a043c0b30596021c048880d044504ce059820d07f604bc16592d9057a03140858cb7058e1d342b9920c825f001c5a3404d800e0314084881e800f07cc0fe81f9009a004c0038ac6809b009c026412d84560d62025c04b019504aea8e84248233122c0654057817605ba010c02100ad020e0418118801f020c00740958106025207dc08301f50276041809c817f020c05f41298106051a090c0830269039e04180e68137020c04d411f8042591a08ec0830925046e04181628127020c049411781060f72089c0830aed0446041825c821f00842b5410d8106008416a410b81061662054c0830151042604187ae820f020c5fc41018042338207ec083133103e601082c081ef020c46340ef80420aea074c0830be9038e041954c81c3020c01093b281b7020c4f440d78042153206ac0832631034e0418cd8819f020c36640cd81061ad2065c0210b2d031e0418aec818b020c06640c1810633c205cc02103610166010932d00b10176010805d00be07aa001c047000502de01082d8816b008410440ad81061e6c13940a780420a92027c165009d0296041879a814300840c1403f804200fc25a409d8e6e036a04dc199037d025e003877c80a30144a024087810e287a048c0872d19023e0038cca806700ccac2408d8332182200ac0150365021e04d833c804f090c00380268107008406b80e302ea07340e482c903b6066c97380b680ff00840f480530a36553a03bc33b000e050439b807f01de020c101810100ed020e03f820315bd01fe1018ae10e4e044419d8737000e050403bc561219900860f780210082079403f8029081a183c01083ed00ed01fe010804103f201fc0f287430c1e2ce41f6840d00ed01fe0f78021008207944c94077884600860f281ef029e) (ReplayFast.packedGroup 5 0x50c0e0819b0012003c163823901e2032c4dc808b009a05c4087933b2ad60a2a00bc18702820004050821f01e213fc0f4804b0002061c0a0821f01e213fc0f483af0012017400780a10baa016404a840f01260bfa000c05d001200a4b808017000227242ae800f030e00649f184c9000b00140078f66803301740048068802f00044e4855d0012003c0c3930f00ca0342004c05d00020754007818703861fdc127825f0506019400b814113ea02d4050800901e201fc064830913924e9c2ae84c90239005e02e825f030e03fc1278065002e017412f824f00ca0a0c3fb8001001e061c00882c7276a002406493a700ba0754066800f01ce0f1200bd5490301000600b8187000202dc0a04001802e003c02e81870fee00049a88f73081a103c06f80291e7a08c43e4401781f2061c02e83e92992005c00c80b72c664c3c3e3837d0051006605b801b06ae01741f494c9002e061cb19930f003a015413b8019013600a4a2d8096803b0174250800f1b820c2c4bf401b80ba0fa4a648017030e008c21380b72c66015498782770033001c0078a71022203347da8f23032a3faa00bc0b700ba0fa40c39633002e5324461936a802f00f400b800f80320094016800f004202040c3933b0282050c0cd811f04710066003805d004a00b400d800f16c61584010807b0032008c00e823502460b1c14789cf0222033459c83932475007602e802107d20094016800f01020064011818700664ed4b6d8331003a00ac08f80d71b4e0d6c22f846908de27dc094874b01fa007a012c0070036003c010807b00ba00640c38265004a019c1f4806b2b3e0d7c35183c1066604141158d4f0526062c06e831f06264c5c17d8b02805b001c00d800f16c6017400c8023005e01a40168031040629d42ac8a82805b017400d802100d2003c00c81871b1605041f4802b0051003e00780b480570cbc374858a801f001c23b801900ba006c239826f00520374017855d039e008cb808043001e04440f6839b2475008602e80190036061cb25802b0042016c014840d005a00dc01a9527027900de0158019058602d2016c0290062162c03096c68057061cb25805d0032006c015802d006e1d6c014947f064d00de0158024805b00ac016801900ba006c01280318eb600a2012c00700ba099400d8b630ac200640118187004900b6003805d0056099400d8b630ac200640118187005a009607a8025219900b600381872c96006c02e802b00321d6ca3f83e916c61584011826500ce0144018803906c20ccc3a59317035a073c016403180a2006c0c3964b28fe00ac042806305fa194c053800700362d8c2b0805d0032)) (q (ReplayFast.packedGroup 3 0x1c002806f014a04540058131089e149c3c1951d1f1610943488c08802700240538005001e001c4bb8207197616ac0de84c30e9a155c27d8ee3023615e40a4804480230004002800f0e9a25dc0758001000e002412392bf0aae01e4047400f800208bc003400d8002011c0034009804e0002003c005000e0004013830280030004009400580820006000800f033d0006003800d00ba0004004800f030e005c163801116c6055c2b084c9000a55245e54011801e01740088074802f017400480012a9200a2006c0070012000409c8b630ac2003c068805d001208d4007800d13720132000c1870002017400b82350076) (q (ReplayFast.packedGroup 2 0x14007800909860044052874d12ee002c002800d0002029c004800f000e000c08691f501123dc42ab801501b203940ad8ae120aa3f7c03782ed281602c4293812b1cdd002e0078005014e00244bb82071976026426180110e9a330c24285c90026332c00580c5161a042c84990211cde502a005c001001e) (ReplayFast.packedGroup 0 0x3000e013c000400380060014004820701a5002600480c68007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34101 : (runProg 6 (evenMask 217) (s34101,get4 s34101 0) p34101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h80 h88 h92 h100 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,Z7010,(R u1 Z3 1)⟩,⟨(R u16 Z787 16),Z4941,(R (R Z7677 u64 64) u88 88),(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6274,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3817,(R Z7152 u108 108),(R u100 Z183 100)⟩,⟨Z1001,Z5069,Z7782,Z1001⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5624 u63 63) u127 127),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2720 113),(R Z6512 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4192,(R Z7363 u108 108),(R u65 Z440 65)⟩,⟨(R Z1199 u88 88),(R (R Z5207 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2874,Z6692,Z2874,Z2874⟩⟩,⟨⟨Z562,Z4444,(R Z7570 u88 88),Z562⟩,⟨(R Z1411 u92 92),Z5323,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z6859,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7032,(R u65 Z34 65)⟩,⟨Z883,(R (R Z4978 u63 63) u127 127),(R (R Z7698 u92 92) u108 108),Z883⟩,⟨(R Z1628 u64 64),Z5499,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),(R Z6400 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z282,Z3868,(R Z7187 u64 64),Z282⟩,⟨(R Z1039 u92 92),(R (R Z5101 u63 63) u127 127),Z7810,(R Z1039 u92 92)⟩,⟨Z1948,Z5673,Z1948,Z1948⟩,⟨Z2772,Z6556,Z2772,Z2772⟩⟩,⟨⟨Z489,Z4256,(R Z7396 u64 64),Z489⟩,⟨(R u8 Z1218 8),Z5230,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2183 u108 108),(R Z5907 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2958 60),Z6725,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z579,Z4546,(R Z7598 u108 108),Z579⟩,⟨(R u60 Z1432 60),Z5350,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2333 45),Z6102,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6894 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R Z7095 u88 88),(R u65 Z69 65)⟩,⟨Z933,Z5007,(R (R Z7716 u92 92) u108 108),Z933⟩,⟨(R Z1735 u36 36),(R (R Z5541 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z4088,(R Z7258 u108 108),Z340⟩,⟨Z1111,Z5143,Z7833,Z1111⟩,⟨Z1974,(R Z5730 u103 103),Z1974,Z1974⟩,⟨Z2797,(R Z6604 u108 108),Z2797,Z2797⟩⟩,⟨⟨Z508,(R (R Z4312 u63 63) u127 127),(R Z7509 u88 88),Z508⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨Z2231,(R Z5988 u92 92),Z2231,Z2231⟩,⟨(R u60 Z3007 60),(R Z6753 u92 92),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4660,(R (R Z7638 u88 88) u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5382 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6146,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3417,Z6954,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z7125 u92 92),(R u65 Z117 65)⟩,⟨Z983,Z5042,Z7743,Z983⟩,⟨(R u100 Z1800 100),(R (R Z5580 u63 63) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2628,(R Z6476 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4140,(R (R Z7332 u88 88) u92 92),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1154,(R (R Z5177 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u8 Z2039 8),(R Z5792 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2846,(R Z6644 u108 108),Z2846,Z2846⟩⟩,⟨⟨Z543,Z4370,(R Z7539 u108 108),Z543⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u60 Z2258 60),Z6020,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3066 60),Z6815,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z724,Z4910,(R Z7661 u88 88),Z724⟩,⟨(R u29 Z1507 29),(R (R Z5414 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u108 108),Z6202,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3503,(R (R Z6981 u64 64) u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7014,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z792 8) 16),(R (R Z4951 u63 63) u127 127),(R (R Z7681 u64 64) u88 88),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3824,Z7158,(R u65 Z226 65)⟩,⟨Z1005,Z5075,Z7794,Z1005⟩,⟨(R u109 Z1906 109),Z5636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R Z6524 u92 92),Z2742,Z2742⟩⟩,⟨⟨Z455,Z4202,Z7371,Z455⟩,⟨(R u8 Z1204 8),Z5213,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2133,Z5848,Z2133,Z2133⟩,⟨Z2883,Z6703,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z566 16),Z4456,(R Z7574 u88 88),(R u16 Z566 16)⟩,⟨(R u60 Z1417 60),Z5329,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),Z6072,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R (R Z6868 u64 64) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7041 u88 88),(R u1 Z39 1)⟩,⟨Z907,(R Z4983 u103 103),(R Z7702 u92 92),Z907⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5508 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3876,(R (R Z7227 u88 88) u92 92),Z293⟩,⟨(R u29 Z1057 29),(R (R Z5114 u63 63) u127 127),(R Z7817 u64 64),(R u29 Z1057 29)⟩,⟨Z1957,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1957,Z1957⟩,⟨Z2776,(R Z6568 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z496,Z4272,Z7493,Z496⟩,⟨Z1223,(R Z5239 u103 103),Z1223,Z1223⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨Z2979,Z6729,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z583 16),Z4596,(R Z7612 u108 108),(R u16 Z583 16)⟩,⟨(R u29 Z1470 29),Z5357,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,Z6909,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R Z7110 u88 88),Z88⟩,⟨Z957,(R Z5021 u103 103),(R Z7721 u92 92),Z957⟩,⟨(R u100 Z1750 100),(R (R Z5558 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2591 49),(R (R Z6452 u88 88) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4114,Z7269,(R (R Z349 u72 72) u103 103)⟩,⟨Z1118,Z5158,(R Z7852 u64 64),Z1118⟩,⟨Z1983,Z5736,Z1983,Z1983⟩,⟨Z2817,Z6613,Z2817,Z2817⟩⟩,⟨⟨Z512,Z4326,(R Z7514 u92 92),Z512⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6775,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4702,(R (R (R Z7642 u64 64) u88 88) u92 92),Z671⟩,⟨(R u93 Z1493 93),Z5388,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),Z6154,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,Z6965,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7131,(R u65 Z127 65)⟩,⟨Z989,(R (R Z5050 u63 63) u127 127),(R Z7752 u108 108),Z989⟩,⟨(R u100 Z1848 100),Z5592,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2660 100),(R Z6484 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u8 Z366 8),Z4154,(R (R Z7336 u88 88) u108 108),(R u8 Z366 8)⟩,⟨Z1169,(R (R Z5186 u63 63) u127 127),Z1169,Z1169⟩,⟨(R u8 Z2046 8),Z5798,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2853,Z6654,Z2853,Z2853⟩⟩,⟨⟨Z547,(R Z4392 u103 103),Z7543,Z547⟩,⟨Z1369,(R (R Z5302 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R Z6028 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6823 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4917,(R Z7665 u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6214,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3528,(R Z6986 u92 92),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7019 u108 108),(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4959,(R Z7685 u88 88),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R Z6358 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,Z7167,(R u65 Z239 65)⟩,⟨Z1009,Z5083,(R Z7800 u108 108),Z1009⟩,⟨Z1930,(R (R Z5646 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨Z475,(R Z4224 u103 103),(R Z7381 u108 108),Z475⟩,⟨Z1210,Z5218,Z1210,Z1210⟩,⟨Z2152,Z5855,Z2152,Z2152⟩,⟨(R u113 Z2921 113),Z6713,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z571 16),Z4470,(R Z7579 u92 92),(R u16 Z571 16)⟩,⟨(R u60 Z1422 60),Z5336,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3304,Z6881,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7060,(R u1 Z45 1)⟩,⟨Z923,Z4991,(R Z7707 u92 92),Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6420,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3881,(R Z7232 u88 88),(R Z297 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z5126 u63 63) u127 127),(R Z7821 u108 108),(R u93 Z1082 93)⟩,⟨Z1966,(R (R Z5701 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2782,Z6582,Z2782,Z2782⟩⟩,⟨⟨Z500,Z4292,(R (R Z7501 u88 88) u92 92),Z500⟩,⟨(R u93 Z1286 93),Z5245,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z5966,Z2197,Z2197⟩,⟨Z2992,(R Z6737 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4614,Z7620,(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1477 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6128 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R Z6920 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R Z7114 u88 88),(R u1 Z92 1)⟩,⟨Z962,(R (R Z5028 u63 63) u127 127),(R Z7730 u92 92),Z962⟩,⟨Z1756,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z6460 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4124,Z7281,(R u8 Z354 8)⟩,⟨Z1141,(R (R Z5164 u63 63) u127 127),Z1141,Z1141⟩,⟨Z1999,(R (R Z5742 u63 63) u127 127),Z1999,Z1999⟩,⟨(R Z2836 u103 103),Z6620,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z531,(R Z4338 u103 103),(R (R Z7521 u64 64) u92 92),Z531⟩,⟨Z1343,(R (R Z5284 u63 63) u127 127),Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R Z6004 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6794 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z715,Z4716,(R Z7650 u88 88),Z715⟩,⟨(R u93 Z1497 93),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),(R Z6167 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3470,(R Z6973 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7143,Z141⟩,⟨Z993,Z5058,(R Z7769 u108 108),Z993⟩,⟨(R u100 Z1856 100),(R Z5600 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2667,(R (R Z6490 u64 64) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4170,(R Z7344 u92 92),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1186,Z5193,Z1186,Z1186⟩,⟨(R u100 Z2068 100),(R (R Z5813 u63 63) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2864 u64 64),Z6668,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z554,Z4414,(R Z7550 u108 108),Z554⟩,⟨Z1401,Z5308,Z1401,Z1401⟩,⟨(R u45 Z2304 45),Z6046,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6827 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z776,(R Z4929 u103 103),(R (R Z7669 u88 88) u108 108),Z776⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6246 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3534,Z6993,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7025,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4967,(R Z7689 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u127 127),(R (R Z5493 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3861,(R Z7171 u64 64),(R u8 Z262 8)⟩,⟨Z1031,Z5093,Z7805,Z1031⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨Z2763,Z6546,Z2763,Z2763⟩⟩,⟨⟨Z483,Z4240,(R Z7387 u64 64),Z483⟩,⟨Z1214,Z5226,Z1214,Z1214⟩,⟨Z2171,(R (R Z5865 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R Z6720 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z575,Z4518,(R Z7583 u92 92),Z575⟩,⟨(R u60 Z1428 60),Z5343,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6889 u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7082,(R u65 Z65 65)⟩,⟨Z928,(R (R Z5001 u63 63) u127 127),(R (R Z7712 u92 92) u108 108),Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6430,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),Z4066,(R Z7240 u92 92),(R u8 Z308 8)⟩,⟨Z1096,(R (R Z5137 u63 63) u127 127),(R Z7828 u108 108),Z1096⟩,⟨Z1970,Z5720,Z1970,Z1970⟩,⟨Z2786,Z6592,Z2786,Z2786⟩⟩,⟨⟨Z504,Z4306,(R (R Z7505 u88 88) u108 108),Z504⟩,⟨Z1304,(R (R Z5257 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R Z2996 u124 124),Z6745,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4636 u103 103),(R (R Z7634 u88 88) u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1485 93),Z5368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R Z6931 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,(R Z7118 u92 92),(R u1 Z103 1)⟩,⟨Z971,(R (R (R Z5035 u63 63) u103 103) u127 127),Z7735,Z971⟩,⟨(R Z1787 u36 36),Z5572,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2615 113),(R (R Z6468 u88 88) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4132,Z7314,(R u16 (R u8 Z358 8) 16)⟩,⟨(R Z1145 u88 88),Z5172,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,(R (R Z5749 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2840,(R Z6632 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z538,Z4356,Z7531,Z538⟩,⟨(R Z1354 u92 92),(R Z5290 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2246,Z6012,Z2246,Z2246⟩,⟨(R u60 Z3056 60),(R Z6806 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4904,(R Z7656 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2453 16),(R Z6186 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3495,(R Z6977 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3795,Z7148,(R u100 Z176 100)⟩,⟨Z997,Z5064,(R Z7778 u108 108),Z997⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5607 u63 63) u127 127),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2682 49),(R Z6500 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z376 8),Z4184,(R Z7351 u92 92),(R u8 Z376 8)⟩,⟨(R Z1195 u88 88),(R Z5200 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R Z5824 u103 103),Z2083,Z2083⟩,⟨Z2868,Z6678,Z2868,Z2868⟩⟩,⟨⟨Z558,Z4426,(R Z7565 u64 64),Z558⟩,⟨(R Z1407 u92 92),Z5316,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6056 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),(R Z6833 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4933,(R Z7673 u88 88),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,Z7001,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7011,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4945,(R Z7678 u88 88),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1555 29),Z5458,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3818,(R Z7154 u108 108),(R u100 Z187 100)⟩,⟨Z1002,Z5071,Z7783,Z1002⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5627 u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2726 113),(R Z6514 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,Z7364,(R u65 Z441 65)⟩,⟨Z1200,Z5208,Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,Z6695,Z2877,Z2877⟩⟩,⟨⟨Z563,Z4448,(R (R Z7571 u88 88) u108 108),Z563⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z6861,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7034,Z35⟩,⟨Z894,Z4979,(R Z7699 u92 92),Z894⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5501,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2549 113),(R Z6402 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3873,Z7207,Z290⟩,⟨(R (R Z1040 u88 88) u92 92),Z5104,(R Z7811 u64 64),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨Z2773,Z6560,Z2773,Z2773⟩⟩,⟨⟨Z491,Z4258,(R Z7397 u64 64),Z491⟩,⟨Z1219,Z5231,Z1219,Z1219⟩,⟨(R Z2184 u108 108),Z5935,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2959 60),Z6726,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z580,(R (R Z4550 u63 63) u127 127),Z7599,Z580⟩,⟨(R u60 Z1433 60),Z5352,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2334 45),Z6108,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z7099,(R u65 Z70 65)⟩,⟨Z934,Z5008,(R Z7718 u92 92),Z934⟩,⟨(R Z1736 u36 36),Z5552,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,(R Z4092 u103 103),Z7259,Z343⟩,⟨Z1114,Z5144,Z7835,Z1114⟩,⟨Z1975,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1975,Z1975⟩,⟨(R Z2808 u63 63),Z6608,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z509,Z4314,(R Z7510 u88 88),Z509⟩,⟨Z1323,Z5264,Z1323,Z1323⟩,⟨Z2232,Z5990,Z2232,Z2232⟩,⟨(R u60 Z3009 60),(R Z6757 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4666,(R (R Z7639 u88 88) u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5383,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3422,Z6956,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R Z7126 u92 92),(R u65 Z118 65)⟩,⟨Z985,(R (R Z5046 u63 63) u127 127),(R Z7747 u64 64),Z985⟩,⟨(R Z1817 u103 103),(R (R Z5583 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2633 60),(R Z6478 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u8 Z363 8),Z4144,(R Z7333 u88 88),(R u8 Z363 8)⟩,⟨Z1155,Z5178,Z1155,Z1155⟩,⟨(R u8 Z2040 8),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2847,(R Z6647 u108 108),Z2847,Z2847⟩⟩,⟨⟨Z544,Z4374,Z7540,Z544⟩,⟨(R Z1359 u92 92),(R (R Z5297 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u60 Z2261 60),Z6022,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3067 60),(R (R Z6818 u88 88) u92 92),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4912,(R Z7662 u88 88),(R u16 Z729 16)⟩,⟨(R u29 Z1508 29),(R (R Z5417 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6204,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3505,(R Z6982 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7015 u64 64),(R u65 Z21 65)⟩,⟨(R u16 Z793 16),Z4952,(R Z7682 u88 88),(R u16 Z793 16)⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,Z7160,(R u65 Z227 65)⟩,⟨Z1006,Z5076,(R Z7797 u108 108),Z1006⟩,⟨(R u109 Z1917 109),(R (R Z5637 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2747,(R Z6528 u92 92),Z2747,Z2747⟩⟩,⟨⟨Z459,Z4206,(R Z7376 u64 64),Z459⟩,⟨Z1205,Z5215,Z1205,Z1205⟩,⟨Z2136,(R (R Z5849 u63 63) u127 127),Z2136,Z2136⟩,⟨(R Z2889 u88 88),Z6704,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z568,Z4462,(R Z7575 u88 88),Z568⟩,⟨Z1418,(R Z5332 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2321 109),(R Z6074 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z6876,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7045,(R u1 Z41 1)⟩,⟨Z920,Z4984,(R Z7703 u92 92),Z920⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5516,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3877,(R Z7229 u88 88),(R Z294 u72 72)⟩,⟨(R u93 Z1070 93),Z5118,(R Z7818 u108 108),(R u93 Z1070 93)⟩,⟨Z1960,(R (R Z5692 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2778,Z6572,Z2778,Z2778⟩⟩,⟨⟨Z497,Z4278,Z7495,Z497⟩,⟨Z1254,Z5240,Z1254,Z1254⟩,⟨(R Z2188 u108 108),Z5960,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2982,Z6734,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z584 16),Z4600,(R Z7616 u108 108),(R u16 Z584 16)⟩,⟨(R u29 Z1471 29),Z5358,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),(R Z6122 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R (R Z7111 u88 88) u108 108),(R u1 Z89 1)⟩,⟨Z958,Z5022,(R Z7723 u92 92),Z958⟩,⟨(R u100 Z1751 100),(R Z5560 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2602 113),(R Z6454 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4118 u63 63) u127 127),(R Z7273 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1119,Z5160,Z1119,Z1119⟩,⟨Z1984,(R (R Z5737 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2820,Z6614,Z2820,Z2820⟩⟩,⟨⟨Z518,Z4328,(R Z7516 u92 92),Z518⟩,⟨Z1333,Z5280,Z1333,Z1333⟩,⟨(R Z2237 u108 108),Z5998,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6777,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4706 u63 63) u127 127),(R Z7644 u88 88),(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),(R (R Z5389 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6155,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,Z6966,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7137,(R u65 Z128 65)⟩,⟨Z990,(R (R Z5053 u63 63) u127 127),Z7754,Z990⟩,⟨(R u100 Z1850 100),Z5593,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2661,(R Z6486 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4156,(R Z7340 u88 88),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1171,Z5188,Z1171,Z1171⟩,⟨(R u8 Z2050 8),(R (R Z5801 u63 63) u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2856,Z6656,Z2856,Z2856⟩⟩,⟨⟨Z548,Z4396,Z7544,Z548⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨(R u45 Z2301 45),Z6030,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6824 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4920 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z5427,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6216,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3530,(R Z6987 u92 92),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7020 u108 108),(R u65 Z25 65)⟩,⟨(R u16 Z800 16),Z4961,(R (R Z7686 u64 64) u88 88),(R u16 Z800 16)⟩,⟨(R u93 Z1590 93),(R Z5483 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3854,Z7168,Z244⟩,⟨Z1018,Z5084,(R Z7801 u108 108),Z1018⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨Z2754,Z6538,Z2754,Z2754⟩⟩,⟨⟨Z478,Z4234,(R (R Z7382 u64 64) u108 108),Z478⟩,⟨(R u8 Z1211 8),Z5220,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2156,(R (R Z5856 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6715,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z572 16),Z4500,(R Z7580 u92 92),(R u16 Z572 16)⟩,⟨(R u60 Z1423 60),Z5338,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3305,(R Z6882 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7061 u108 108),(R u65 Z62 65)⟩,⟨Z924,(R Z4994 u103 103),(R Z7708 u92 92),Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6424 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z4054,(R Z7235 u88 88),Z298⟩,⟨(R u93 Z1083 93),Z5129,(R Z7823 u108 108),(R u93 Z1083 93)⟩,⟨Z1967,(R (R Z5704 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2783,Z6584,Z2783,Z2783⟩⟩,⟨⟨Z501,Z4294,(R Z7502 u88 88),Z501⟩,⟨(R u93 Z1287 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨(R Z2993 u124 124),Z6740,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4620 u63 63) u127 127),Z7628,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1481 29),Z5364,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7115 u88 88),(R u1 Z100 1)⟩,⟨Z967,(R Z5030 u103 103),(R (R Z7731 u64 64) u92 92),Z967⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z6462 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4126,(R Z7308 u88 88),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1142 u88 88),(R Z5167 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨(R (R Z2837 u103 103) u127 127),Z6624,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z535,(R Z4340 u103 103),Z7522,Z535⟩,⟨Z1350,(R Z5286 u103 103),Z1350,Z1350⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R Z3051 u127 127),(R Z6795 u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z716,(R (R Z4720 u63 63) u127 127),(R Z7652 u88 88),Z716⟩,⟨(R u93 Z1498 93),Z5399,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R Z6168 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3471,(R Z6974 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3765,(R Z7145 u108 108),(R u8 Z158 8)⟩,⟨Z994,Z5059,(R Z7775 u64 64),Z994⟩,⟨(R u100 Z1857 100),Z5601,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2670 100),(R (R Z6491 u64 64) u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4174,(R Z7345 u92 92),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨Z2070,(R (R Z5816 u63 63) u127 127),Z2070,Z2070⟩,⟨(R Z2865 u64 64),(R Z6672 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z555,Z4416,Z7552,Z555⟩,⟨Z1402,(R (R Z5309 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u45 Z2305 45),Z6050,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4930,(R (R Z7670 u88 88) u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1532 93),Z5436,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6248 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,(R Z6994 u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7027,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4968,(R Z7691 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3863,(R Z7172 u64 64),(R u8 Z263 8)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5096,Z7806,(R (R Z1036 u88 88) u92 92)⟩,⟨Z1941,Z5661,Z1941,Z1941⟩,⟨Z2764,Z6548,Z2764,Z2764⟩⟩,⟨⟨Z485,(R (R Z4250 u63 63) u127 127),(R Z7391 u64 64),Z485⟩,⟨(R u8 Z1215 8),(R Z5227 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2172,(R (R Z5868 u63 63) u127 127),Z2172,Z2172⟩,⟨(R u113 Z2939 113),Z6722,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4534,(R Z7586 u92 92),(R u16 Z576 16)⟩,⟨(R u60 Z1429 60),(R Z5344 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6890 u92 92),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z7083 u88 88),(R u65 Z66 65)⟩,⟨Z930,Z5003,(R (R Z7713 u92 92) u108 108),Z930⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6432,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z309 8),Z4070,(R (R Z7241 u92 92) u108 108),(R u8 Z309 8)⟩,⟨Z1102,Z5139,(R (R Z7829 u64 64) u108 108),Z1102⟩,⟨Z1971,(R (R Z5724 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2787,Z6596,Z2787,Z2787⟩⟩,⟨⟨Z505,Z4308,(R Z7506 u88 88),Z505⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨Z2212,(R Z5982 u88 88),Z2212,Z2212⟩,⟨Z2997,Z6746,Z2997,Z2997⟩⟩,⟨⟨Z618,(R Z4644 u103 103),(R (R Z7635 u88 88) u92 92),Z618⟩,⟨(R u93 Z1486 93),Z5369,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6138,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,(R Z6947 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R Z7120 u92 92),(R u1 Z104 1)⟩,⟨Z979,Z5036,Z7738,Z979⟩,⟨(R Z1788 u36 36),Z5573,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2616 113),(R Z6470 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4134,(R Z7319 u64 64),(R u8 Z359 8)⟩,⟨Z1146,Z5173,Z1146,Z1146⟩,⟨Z2033,(R (R Z5752 u63 63) u127 127),Z2033,Z2033⟩,⟨Z2841,(R Z6634 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z539,Z4362,(R Z7532 u108 108),Z539⟩,⟨(R Z1355 u92 92),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 Z2248 60),Z6014,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),(R Z6807 u92 92),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4905,(R Z7657 u88 88),(R Z720 u80 80)⟩,⟨(R u29 Z1504 29),Z5410,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2456 u64 64),(R Z6192 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,(R Z6978 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3799,Z7149,(R u100 Z177 100)⟩,⟨Z998,Z5066,(R Z7779 u108 108),Z998⟩,⟨(R (R u100 Z1866 100) u108 108),Z5620,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2708 113),(R Z6502 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,(R (R Z4186 u63 63) u127 127),(R (R Z7352 u64 64) u92 92),Z406⟩,⟨(R Z1196 u88 88),Z5202,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2869,Z6680,Z2869,Z2869⟩⟩,⟨⟨Z559,Z4434,(R (R Z7567 u88 88) u92 92),Z559⟩,⟨(R Z1408 u92 92),Z5318,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6058 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R Z6835 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4936 u63 63) u127 127),(R Z7674 u88 88),(R u16 Z784 16)⟩,⟨(R u93 Z1536 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6264,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7012,(R u1 Z9 1)⟩,⟨(R u16 Z790 16),Z4947,(R Z7679 u88 88),(R u16 Z790 16)⟩,⟨(R u29 Z1556 29),Z5459,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3821,(R Z7155 u108 108),(R Z188 u72 72)⟩,⟨Z1003,(R (R Z5072 u63 63) u127 127),Z7784,Z1003⟩,⟨(R u45 Z1873 45),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R Z6516 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R Z7369 u64 64),(R u65 Z446 65)⟩,⟨Z1202,Z5209,Z1202,Z1202⟩,⟨(R u109 Z2121 109),Z5845,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,Z6696,Z2878,Z2878⟩⟩,⟨⟨Z564,Z4450,(R Z7572 u88 88),Z564⟩,⟨Z1414,(R (R Z5326 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z6862 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7035 u64 64),(R u1 Z37 1)⟩,⟨Z905,Z4980,(R Z7700 u92 92),Z905⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5502 u63 63) u127 127),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2550 113),(R Z6404 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3874,Z7209,Z291⟩,⟨(R (R Z1041 u88 88) u92 92),Z5109,Z7813,(R (R Z1041 u88 88) u92 92)⟩,⟨Z1953,(R (R Z5679 u63 63) u127 127),Z1953,Z1953⟩,⟨Z2774,Z6564,Z2774,Z2774⟩⟩,⟨⟨Z492,Z4260,(R Z7489 u88 88),Z492⟩,⟨(R u8 Z1220 8),(R (R Z5234 u63 63) u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2185 u108 108),Z5954,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z2962 60),Z6727,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z581,(R (R Z4552 u63 63) u127 127),Z7606,Z581⟩,⟨Z1434,Z5354,Z1434,Z1434⟩,⟨(R u45 Z2335 45),Z6114,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R Z7106 u64 64),(R u65 Z71 65)⟩,⟨Z936,Z5010,(R Z7719 u92 92),Z936⟩,⟨Z1737,Z5554,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6448 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4102,Z7262,(R Z347 u72 72)⟩,⟨Z1116,Z5146,Z7840,Z1116⟩,⟨Z1976,Z5733,Z1976,Z1976⟩,⟨(R Z2809 u63 63),Z6610,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z510,Z4316,(R (R Z7511 u64 64) u88 88),Z510⟩,⟨Z1327,Z5266,Z1327,Z1327⟩,⟨Z2233,Z5992,Z2233,Z2233⟩,⟨Z3041,Z6771,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4668,(R (R Z7640 u88 88) u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5385,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,(R Z6959 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R (R Z7127 u64 64) u92 92),(R u65 Z125 65)⟩,⟨Z986,Z5047,(R Z7748 u108 108),Z986⟩,⟨(R u100 Z1845 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u60 Z2646 60),(R Z6480 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4146,(R Z7334 u88 88),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1158,(R (R Z5182 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2044,Z5796,Z2044,Z2044⟩,⟨Z2850,(R Z6648 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z545,Z4378,Z7541,Z545⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨(R Z2264 u36 36),Z6024,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u60 Z3068 60),(R Z6821 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z750,Z4915,(R Z7663 u88 88),Z750⟩,⟨(R u29 Z1509 29),Z5420,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6208 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3506,(R Z6984 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7016 u108 108),(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4953,(R Z7683 u88 88),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1580 93),Z5476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z6354 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3827,Z7161,(R u65 Z232 65)⟩,⟨Z1007,Z5077,(R Z7798 u108 108),Z1007⟩,⟨(R Z1920 u103 103),(R (R Z5642 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R (R Z6532 u64 64) u92 92),Z2748,Z2748⟩⟩,⟨⟨Z471,Z4210,(R Z7377 u108 108),Z471⟩,⟨(R u8 Z1207 8),Z5216,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2150,(R (R Z5852 u63 63) u127 127),Z2150,Z2150⟩,⟨(R Z2891 u88 88),(R Z6708 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z569,Z4464,(R Z7576 u88 88),Z569⟩,⟨Z1419,Z5333,Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R Z6076 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z6877 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7056 u88 88),(R u1 Z42 1)⟩,⟨Z921,Z4986,(R (R Z7705 u92 92) u108 108),Z921⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R Z5520 u63 63) u127 127),(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2554 113),Z6416,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3878,(R Z7230 u88 88),(R Z295 u72 72)⟩,⟨(R u93 Z1076 93),Z5122,(R Z7819 u108 108),(R u93 Z1076 93)⟩,⟨Z1962,(R (R Z5697 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2780,(R Z6576 u108 108),Z2780,Z2780⟩⟩,⟨⟨Z498,Z4280,Z7496,Z498⟩,⟨(R u29 Z1255 29),Z5241,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨Z2990,Z6735,Z2990,Z2990⟩⟩,⟨⟨Z585,Z4606,Z7618,Z585⟩,⟨(R u29 Z1473 29),Z5359,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z6124 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z6914,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R Z7112 u88 88),(R u1 Z90 1)⟩,⟨Z959,Z5024,(R Z7724 u92 92),Z959⟩,⟨(R u100 Z1752 100),(R Z5561 u103 103),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2603 113),(R Z6456 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4120 u63 63) u127 127),(R Z7275 u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1121,Z5161,Z1121,Z1121⟩,⟨Z1987,Z5738,Z1987,Z1987⟩,⟨(R (R Z2834 u103 103) u127 127),Z6615,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z519,Z4334,(R Z7517 u92 92),Z519⟩,⟨Z1341,Z5281,Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6778 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z696,(R (R Z4708 u63 63) u127 127),(R (R Z7645 u88 88) u108 108),Z696⟩,⟨(R u93 Z1495 93),(R Z5392 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z6156,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3463,Z6969,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7138 u108 108),(R u65 Z129 65)⟩,⟨Z991,(R (R Z5056 u63 63) u127 127),Z7756,Z991⟩,⟨(R u100 Z1851 100),(R (R Z5597 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2664 100),(R Z6488 u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4160 u103 103),(R Z7341 u88 88),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1172,(R (R Z5189 u63 63) u127 127),Z1172,Z1172⟩,⟨(R Z2051 u36 36),(R (R Z5806 u63 63) u127 127),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨Z550,Z4402,(R Z7545 u64 64),Z550⟩,⟨Z1380,Z5305,Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z6034,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3105,(R Z6825 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z773 u80 80),Z4924,(R (R Z7667 u88 88) u108 108),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6220,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,(R Z6989 u92 92),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7022,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4962,(R (R Z7687 u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z6374 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3859,(R Z7169 u64 64),Z247⟩,⟨Z1019,(R (R Z5087 u63 63) u127 127),Z7803,Z1019⟩,⟨Z1936,(R (R Z5649 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2757,Z6540,Z2757,Z2757⟩⟩,⟨⟨Z479,Z4236,Z7383,Z479⟩,⟨Z1212,(R (R Z5221 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2157,(R (R Z5859 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u113 Z2928 113),Z6717,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,(R (R Z4510 u63 63) u127 127),(R (R Z7581 u92 92) u108 108),Z573⟩,⟨(R u60 Z1426 60),(R (R Z5339 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3306,(R Z6883 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7066,(R u65 Z63 65)⟩,⟨Z926,Z4996,(R Z7709 u92 92),Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5533,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4056,(R Z7236 u88 88),(R Z299 u72 72)⟩,⟨(R u93 Z1088 93),Z5132,(R Z7824 u108 108),(R u93 Z1088 93)⟩,⟨Z1968,(R (R Z5707 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2784,Z6586,Z2784,Z2784⟩⟩,⟨⟨Z502,Z4298,(R Z7503 u88 88),Z502⟩,⟨(R u93 Z1292 93),Z5247,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z5974,Z2199,Z2199⟩,⟨(R Z2994 u124 124),(R Z6741 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4624 u103 103),(R Z7629 u64 64),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),(R Z5365 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6132,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,Z6927,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R Z7116 u88 88),(R u1 Z101 1)⟩,⟨Z969,(R Z5031 u103 103),(R (R Z7732 u64 64) u92 92),Z969⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z6464 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4128,(R Z7309 u92 92),(R u8 Z356 8)⟩,⟨(R Z1143 u88 88),(R Z5168 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2002,Z5745,Z2002,Z2002⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6625 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z536,Z4348,Z7523,Z536⟩,⟨Z1352,(R Z5287 u103 103),Z1352,Z1352⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,⟨(R u60 Z3054 60),Z6798,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z717,(R (R Z4730 u63 63) u127 127),(R (R Z7653 u88 88) u108 108),Z717⟩,⟨(R u93 Z1499 93),Z5401,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6178,Z2435,Z2435⟩,⟨Z3488,(R (R Z6975 u88 88) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3793,Z7146,(R Z165 u36 36)⟩,⟨Z995,Z5060,(R Z7776 u108 108),Z995⟩,⟨(R u100 Z1860 100),Z5603,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2673 100),(R (R Z6492 u64 64) u88 88),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R u8 Z372 8),Z4176,(R (R Z7346 u92 92) u108 108),(R u8 Z372 8)⟩,⟨Z1193,Z5196,Z1193,Z1193⟩,⟨(R u100 Z2073 100),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2866 u64 64),Z6674,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z556,(R (R Z4418 u63 63) u127 127),Z7554,Z556⟩,⟨Z1404,(R (R Z5312 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z6052,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6831 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),Z4931,(R (R Z7671 u88 88) u108 108),(R u16 Z780 16)⟩,⟨(R u93 Z1533 93),Z5438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6252 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z6995,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,Z7028,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4971 u103 103),(R Z7692 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1620 16),Z5495,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3864,(R Z7176 u88 88),Z267⟩,⟨(R (R Z1037 u88 88) u92 92),Z5097,(R Z7807 u64 64),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1943,(R (R Z5662 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2769,Z6550,Z2769,Z2769⟩⟩,⟨⟨Z486,(R (R Z4252 u63 63) u127 127),(R Z7394 u64 64),Z486⟩,⟨Z1216,Z5228,Z1216,Z1216⟩,⟨Z2180,(R (R Z5871 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2942,Z6723,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z577 16),Z4538,Z7588,(R u16 Z577 16)⟩,⟨Z1430,Z5345,Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R Z6098 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6892,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7084 u92 92),(R u65 Z67 65)⟩,⟨Z931,(R Z5004 u103 103),(R (R Z7714 u92 92) u108 108),Z931⟩,⟨(R Z1733 u36 36),Z5537,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6434,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z310 8),Z4078,(R Z7242 u92 92),(R u8 Z310 8)⟩,⟨Z1107,Z5141,(R Z7830 u108 108),Z1107⟩,⟨Z1972,(R Z5727 u103 103),Z1972,Z1972⟩,⟨Z2791,(R Z6600 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z506,(R (R Z4309 u63 63) u127 127),(R Z7507 u88 88),Z506⟩,⟨Z1309,(R Z5260 u103 103),Z1309,Z1309⟩,⟨Z2229,(R Z5984 u88 88),Z2229,Z2229⟩,⟨(R Z2998 u124 124),(R Z6747 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R (R Z7636 u88 88) u92 92) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5371,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z6142 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3395,(R Z6948 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z7121 u92 92) u108 108),(R u65 Z115 65)⟩,⟨Z980,Z5037,(R Z7741 u108 108),Z980⟩,⟨(R Z1789 u36 36),(R (R Z5576 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2617 113),(R Z6472 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4136,(R Z7320 u88 88),(R u8 Z360 8)⟩,⟨(R Z1147 u88 88),Z5174,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2034 8),(R Z5789 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2843,(R Z6636 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z541,(R (R Z4366 u63 63) u127 127),Z7533,Z541⟩,⟨(R Z1356 u92 92),Z5292,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u60 Z2252 60),Z6016,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3061 60),Z6810,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4906,(R Z7658 u88 88),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z6196,Z2469,Z2469⟩,⟨Z3498,(R Z6979 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z181,Z3813,Z7150,Z181⟩,⟨Z999,Z5067,(R Z7780 u108 108),Z999⟩,⟨(R u100 Z1867 100),Z5621,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2713 113),(R Z6504 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4188 u63 63) u127 127),Z7356,(R u1 Z408 1)⟩,⟨(R Z1197 u88 88),Z5203,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2089 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2871,Z6682,Z2871,Z2871⟩⟩,⟨⟨Z560,(R Z4440 u103 103),(R Z7568 u88 88),Z560⟩,⟨(R Z1409 u92 92),Z5320,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6060 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z6836 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4939,(R Z7675 u88 88),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1552,Z5445,Z1552,Z1552⟩,⟨(R u113 Z2513 113),(R Z6268 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7007,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7013,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4948,(R Z7680 u88 88),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7156 u108 108),(R u65 Z221 65)⟩,⟨Z1004,Z5073,Z7785,Z1004⟩,⟨(R u109 Z1905 109),Z5633,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6520 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R Z7370 u108 108),(R u65 Z447 65)⟩,⟨Z1203,Z5211,Z1203,Z1203⟩,⟨(R u109 Z2122 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,Z6701,Z2880,Z2880⟩⟩,⟨⟨Z565,Z4454,(R Z7573 u88 88),Z565⟩,⟨Z1415,Z5328,Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z6070,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,(R Z6867 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R Z7036 u64 64),(R u1 Z38 1)⟩,⟨Z906,Z4982,(R Z7701 u92 92),Z906⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5505 u63 63) u127 127),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2551 113),(R Z6408 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3875,Z7221,Z292⟩,⟨(R u29 Z1044 29),Z5110,Z7815,(R u29 Z1044 29)⟩,⟨Z1954,(R Z5681 u103 103),Z1954,Z1954⟩,⟨Z2775,(R Z6566 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z495,Z4270,(R Z7490 u92 92),Z495⟩,⟨(R u8 Z1221 8),Z5238,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2186 u108 108),Z5956,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6728,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z582 16),(R Z4592 u103 103),(R Z7611 u64 64),(R u16 Z582 16)⟩,⟨(R u29 Z1468 29),Z5356,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3331,Z6899,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z87,Z3688,(R (R Z7107 u88 88) u92 92),Z87⟩,⟨Z941,(R (R Z5011 u63 63) u127 127),(R Z7720 u92 92),Z941⟩,⟨(R u100 Z1749 100),Z5555,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),(R (R Z6450 u88 88) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4108,Z7266,(R (R Z348 u72 72) u103 103)⟩,⟨Z1117,(R (R Z5147 u63 63) u127 127),(R Z7847 u64 64),Z1117⟩,⟨Z1978,Z5734,Z1978,Z1978⟩,⟨Z2810,Z6612,Z2810,Z2810⟩⟩,⟨⟨Z511,Z4318,(R Z7513 u92 92),Z511⟩,⟨Z1329,(R (R Z5267 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨Z3045,(R Z6772 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4692 u63 63) u127 127),(R (R Z7641 u88 88) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5386,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),Z6152,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3458,Z6963,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7130 u108 108),(R u65 Z126 65)⟩,⟨Z988,Z5049,(R Z7749 u108 108),Z988⟩,⟨(R u100 Z1847 100),Z5587,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2651 u36 36),(R Z6482 u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u8 Z365 8),Z4148,(R Z7335 u88 88),(R u8 Z365 8)⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨(R u8 Z2045 8),Z5797,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2852,(R (R Z6652 u64 64) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z546,Z4388,Z7542,Z546⟩,⟨Z1368,Z5299,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R Z6026 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),(R (R Z6822 u88 88) u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z768,Z4916,(R Z7664 u88 88),Z768⟩,⟨(R u29 Z1510 29),Z5425,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2485 u80 80),Z6212,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3527,(R (R Z6985 u92 92) u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7017 u108 108),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4955,(R (R Z7684 u64 64) u88 88),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1581 93),Z5477,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z6356 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7166 u64 64),(R u65 Z233 65)⟩,⟨Z1008,Z5079,(R Z7799 u108 108),Z1008⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨Z2749,Z6534,Z2749,Z2749⟩⟩,⟨⟨Z472,Z4212,(R Z7379 u108 108),Z472⟩,⟨(R u8 Z1209 8),Z5217,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,⟨(R Z2892 u88 88),(R Z6712 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4466 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),(R u16 Z570 16)⟩,⟨(R u60 Z1420 60),Z5335,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z6879,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7059,(R u1 Z44 1)⟩,⟨Z922,(R (R Z4990 u63 63) u127 127),(R Z7706 u92 92),Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5526,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6418,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R (R Z7231 u88 88) u108 108),(R Z296 u72 72)⟩,⟨(R u93 Z1077 93),Z5125,(R Z7820 u108 108),(R u93 Z1077 93)⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨Z2781,Z6580,Z2781,Z2781⟩⟩,⟨⟨Z499,Z4288,Z7498,Z499⟩,⟨(R u93 Z1281 93),Z5242,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2192,Z5964,Z2192,Z2192⟩,⟨Z2991,(R Z6736 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z593,Z4608,Z7619,Z593⟩,⟨(R u29 Z1474 29),Z5361,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z6126 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R Z7113 u88 88),(R u1 Z91 1)⟩,⟨Z960,Z5025,(R Z7725 u92 92),Z960⟩,⟨(R u100 Z1753 100),(R Z5562 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),(R Z6458 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4122,Z7278,(R Z352 u103 103)⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨Z1996,Z5739,Z1996,Z1996⟩,⟨(R Z2835 u127 127),Z6616,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z522,Z4336,(R Z7519 u92 92),Z522⟩,⟨Z1342,Z5283,Z1342,Z1342⟩,⟨(R Z2239 u108 108),(R Z6002 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3049 u124 124),Z6793,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z714,Z4714,(R Z7646 u88 88),Z714⟩,⟨(R u93 Z1496 93),(R Z5393 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z6164,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3469,(R (R Z6971 u88 88) u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7139,(R u65 Z130 65)⟩,⟨Z992,Z5057,Z7757,Z992⟩,⟨(R u100 Z1854 100),Z5599,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2666 100),(R (R Z6489 u64 64) u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u8 Z369 8),Z4168,(R (R Z7342 u64 64) u88 88),(R u8 Z369 8)⟩,⟨Z1173,(R (R Z5192 u63 63) u127 127),Z1173,Z1173⟩,⟨(R u100 Z2067 100),(R (R Z5810 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2861 u64 64),Z6664,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z551,Z4408,(R Z7546 u108 108),Z551⟩,⟨Z1383,(R (R Z5306 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6036,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6826 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z774 u80 80),Z4926,(R (R Z7668 u88 88) u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1530 93),Z5432,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,(R Z6990 u92 92),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7024,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4965 u63 63) u127 127),(R Z7688 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5490,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3860,Z7170,(R u8 Z261 8)⟩,⟨Z1025,Z5090,Z7804,Z1025⟩,⟨Z1937,(R (R Z5652 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2759,(R Z6544 u108 108),Z2759,Z2759⟩⟩,⟨⟨Z482,Z4238,Z7386,Z482⟩,⟨(R u8 Z1213 8),Z5224,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2159,(R (R Z5862 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z6719 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z574,(R (R Z4512 u63 63) u127 127),(R Z7582 u92 92),Z574⟩,⟨Z1427,Z5341,Z1427,Z1427⟩,⟨(R u109 Z2328 109),Z6088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3310,Z6885,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z7067 u64 64),(R u65 Z64 65)⟩,⟨Z927,Z4997,(R Z7710 u92 92),Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6428,Z2574,Z2574⟩⟩,⟨⟨Z300,Z4064,(R Z7239 u92 92),Z300⟩,⟨Z1095,Z5133,(R Z7825 u108 108),Z1095⟩,⟨Z1969,(R Z5717 u103 103),Z1969,Z1969⟩,⟨Z2785,Z6588,Z2785,Z2785⟩⟩,⟨⟨Z503,Z4300,(R Z7504 u88 88),Z503⟩,⟨(R u93 Z1293 93),Z5253,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R Z2995 u124 124),Z6744,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4628 u103 103),(R (R Z7633 u88 88) u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1484 93),Z5366,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,Z6930,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R Z7117 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z970,(R Z5032 u103 103),(R Z7734 u108 108),Z970⟩,⟨(R Z1786 u36 36),(R (R Z5571 u63 63) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2614 113),(R (R Z6466 u88 88) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4130,Z7312,(R u8 Z357 8)⟩,⟨(R Z1144 u88 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,(R (R Z5746 u63 63) u127 127),Z2030,Z2030⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6628 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z537,Z4354,Z7525,Z537⟩,⟨Z1353,(R Z5288 u103 103),Z1353,Z1353⟩,⟨(R u60 Z2245 60),Z6010,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),Z6803,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4732 u63 63) u127 127),(R Z7654 u88 88),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5402 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2448 16),Z6184,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3489,(R Z6976 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3794,Z7147,Z175⟩,⟨Z996,Z5062,(R Z7777 u108 108),Z996⟩,⟨(R u100 Z1863 100),Z5606,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2676 u124 124),(R Z6496 u92 92),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4182,(R Z7349 u92 92),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1194,Z5197,Z1194,Z1194⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5823 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨Z557,(R (R Z4420 u63 63) u127 127),Z7562,Z557⟩,⟨Z1406,Z5313,Z1406,Z1406⟩,⟨(R u45 Z2310 45),(R Z6054 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R (R Z6832 u92 92) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z781 16),Z4932,(R (R (R Z7672 u64 64) u88 88) u108 108),(R u16 Z781 16)⟩,⟨(R u93 Z1534 93),Z5439,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z6996,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7030 u64 64),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4977,(R Z7695 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),(R (R Z5498 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2531 49),(R Z6398 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z281,Z3866,(R Z7181 u108 108),Z281⟩,⟨(R Z1038 u88 88),Z5098,Z7808,(R Z1038 u88 88)⟩,⟨Z1946,(R Z5672 u103 103),Z1946,Z1946⟩,⟨Z2771,Z6552,Z2771,Z2771⟩⟩,⟨⟨Z488,Z4254,Z7395,Z488⟩,⟨(R u8 Z1217 8),Z5229,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2182,Z5902,Z2182,Z2182⟩,⟨Z2946,(R Z6724 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z578 16),Z4540,Z7591,(R u16 Z578 16)⟩,⟨(R u60 Z1431 60),Z5347,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2332 45),(R Z6100 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u127 127),Z6893,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z7087,(R u65 Z68 65)⟩,⟨Z932,Z5006,(R (R Z7715 u92 92) u108 108),Z932⟩,⟨(R Z1734 u36 36),Z5538,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z4080,(R Z7245 u92 92),Z320⟩,⟨Z1108,Z5142,(R (R Z7832 u64 64) u108 108),Z1108⟩,⟨Z1973,(R Z5728 u103 103),Z1973,Z1973⟩,⟨Z2794,(R Z6602 u108 108),Z2794,Z2794⟩⟩,⟨⟨Z507,(R (R Z4310 u63 63) u127 127),(R Z7508 u88 88),Z507⟩,⟨Z1321,Z5261,Z1321,Z1321⟩,⟨Z2230,(R Z5986 u92 92),Z2230,Z2230⟩,⟨Z2999,Z6748,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4652,(R (R Z7637 u88 88) u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R Z6144 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,Z6951,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7122 u92 92),(R u65 Z116 65)⟩,⟨Z981,(R (R Z5041 u63 63) u127 127),Z7742,Z981⟩,⟨(R u100 Z1799 100),Z5579,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2626,(R Z6474 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4138,(R Z7331 u64 64),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1148,Z5176,Z1148,Z1148⟩,⟨Z2038,(R Z5791 u103 103),Z2038,Z2038⟩,⟨Z2844,(R Z6640 u108 108),Z2844,Z2844⟩⟩,⟨⟨Z542,(R (R Z4368 u63 63) u127 127),Z7536,Z542⟩,⟨(R Z1357 u92 92),Z5293,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 Z2254 60),Z6018,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3062 60),Z6812,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z722,Z4907,(R (R Z7660 u88 88) u108 108),Z722⟩,⟨(R u29 Z1506 29),Z5413,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6200,Z2475,Z2475⟩,⟨Z3500,(R Z6980 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3816,(R Z7151 u64 64),(R u100 Z182 100)⟩,⟨Z1000,Z5068,(R (R Z7781 u64 64) u108 108),Z1000⟩,⟨(R (R u100 Z1868 100) u108 108),Z5623,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R Z7361 u64 64),(R u65 Z434 65)⟩,⟨(R Z1198 u88 88),Z5204,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R Z6688 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z561,Z4442,(R Z7569 u88 88),Z561⟩,⟨(R Z1410 u92 92),Z5322,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R Z6856 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4940,(R Z7676 u88 88),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z7009 u108 108),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34101 ok34101)
